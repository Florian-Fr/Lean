module

public import TopComb.Mackey.StableOrbits.FiniteSetDetection

/-!
# The stable transfer of a map of finite `G`-sets

Let `G` be a finite group and let `α : Z → A` be a map of finite `G`-sets. For an embedding of `Z`
in a representation `V` with disjoint balls about the points of `Z` the **transfer map**

`S^V ∧ A⁺ → S^V ∧ Z⁺`

(`TopComb.SeparatedPoints.fibreTransfer`) sends `v ∧ t` to `q_s(v) ∧ s` if `v` lies in the ball
about a point `s` with `α(s) = t`, where `q_s` is the collapse onto this ball, and to the base
point if there is no such `s`. Its class `α^! ∈ ω₀ᴳ(A⁺; Z⁺)` (`TopComb.StableClasses.transferOf`)
does not depend on the embedding (`TopComb.SeparatedPoints.stableClass_fibreTransfer`). For the map
`Z → pt` this is the transfer map of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
p. 157.

* `TopComb.StableClasses.transferOf_comp`: `(α ∘ α')^! = α'^! ∘ α^!`.
* `TopComb.StableClasses.transferOf_pullback`: `α^! ∘ β₊ = β'₊ ∘ α'^!` for a pullback square.
* `TopComb.StableClasses.transferOf_injective`: the transfer of an injective map `Z → A` is the
  map `A⁺ → Z⁺` which is inverse to `α` on the image and sends the other points to the base point.

The proofs compare entries (`TopComb.StableClasses.ext_entryHom`): the components of the transfer
maps are collapse maps, which are homotopic to the identity, or constant. The results are used for
the category of stable maps between orbits, loc. cit., IV.(8.14), Exercise 3, p. 278.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

universe u

attribute [local instance] continuousConstSMul_of_discreteSpace realSMulCommClass_of_complex

namespace SeparatedPoints

/-! ### The transfer map -/

section Map

variable {G : Type*} [Group G] {A Z V : Type*} [MulAction G A] [MulAction G Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V] (a : SeparatedPoints G Z V)

open Classical in
/-- The transfer map on the slice of the points `s` with a given property: in the ball about such
an `s` it is `x ↦ q_s(x) ∧ s`, and it is constant outside these balls. -/
def partialTransfer (P : Z → Prop) (x : OnePoint V) :
    RepSuspension G V (AddBasepoint.smul_base (G := G) (Z := Z)) :=
  if h : ∃ s, P s ∧ x ∈ a.ball s then Smash.mk (a.collapse h.choose x) (Sum.inl h.choose)
  else Smash.base

theorem partialTransfer_of_mem {P : Z → Prop} {s : Z} (hs : P s) {x : OnePoint V}
    (h : x ∈ a.ball s) : a.partialTransfer P x = Smash.mk (a.collapse s x) (Sum.inl s) := by
  have h1 : ∃ s, P s ∧ x ∈ a.ball s := ⟨s, hs, h⟩
  have h2 : h1.choose = s := by
    by_contra h3
    exact disjoint_left.1 (a.disjoint_ball h3) h1.choose_spec.2 h
  rw [partialTransfer, dite_eq_left h1, h2]

theorem partialTransfer_of_notMem {P : Z → Prop} {x : OnePoint V}
    (h : ∀ s, P s → x ∉ a.ball s) : a.partialTransfer P x = Smash.base :=
  dite_eq_right fun ⟨s, hs, hs'⟩ ↦ h s hs hs'

theorem partialTransfer_cases (P : Z → Prop) (x : OnePoint V) :
    (∃ s, P s ∧ x ∈ a.ball s ∧ a.partialTransfer P x = Smash.mk (a.collapse s x) (Sum.inl s)) ∨
      (∀ s, P s → x ∉ a.ball s) ∧ a.partialTransfer P x = Smash.base := by
  by_cases h : ∃ s, P s ∧ x ∈ a.ball s
  · obtain ⟨s, hs, hs'⟩ := h
    exact .inl ⟨s, hs, hs', a.partialTransfer_of_mem hs hs'⟩
  · have h1 : ∀ s, P s → x ∉ a.ball s := fun s hs hs' ↦ h ⟨s, hs, hs'⟩
    exact .inr ⟨h1, a.partialTransfer_of_notMem h1⟩

theorem continuous_partialTransfer [TopologicalSpace Z] [Finite Z] [FiniteDimensional ℝ V]
    (P : Z → Prop) : Continuous (a.partialTransfer P) := by
  let C : Option {s // P s} → Set (OnePoint V) := fun o ↦
    o.elim {x | ∀ s : {s // P s}, a.collapse s x = ∞} fun s ↦ a.ball s
  have hC : ∀ x, ∃ o, x ∈ C o := fun x ↦ by
    by_cases h : ∃ s, P s ∧ x ∈ a.ball s
    · obtain ⟨s, hs, hs'⟩ := h
      exact ⟨Option.some ⟨s, hs⟩, hs'⟩
    · exact ⟨none, fun s ↦ a.collapse_eq_infty fun hs ↦ h ⟨s, s.2, hs⟩⟩
  refine (locallyFinite_of_finite C).continuous (eq_univ_of_forall fun x ↦ mem_iUnion.2 (hC x))
    (fun o ↦ ?_) fun o ↦ ?_
  · cases o with
    | none =>
      change IsClosed {x | ∀ s : {s // P s}, a.collapse s x = ∞}
      rw [ofPred_forall]
      exact isClosed_iInter fun s ↦ isClosed_eq (a.continuous_collapse s) continuous_const
    | some s => exact a.isClosed_ball s
  · cases o with
    | none =>
      refine (continuousOn_const (c := Smash.base)).congr fun x hx ↦ ?_
      rcases a.partialTransfer_cases P x with ⟨s, hs, -, h⟩ | ⟨-, h⟩
      · refine h.trans ?_
        rw [hx ⟨s, hs⟩]
        exact Smash.mk_left _
      · exact h
    | some s =>
      have h1 : Continuous fun x : OnePoint V ↦ (Smash.mk (a.collapse s x) (Sum.inl s.1) :
          RepSuspension G V (AddBasepoint.smul_base (G := G) (Z := Z))) :=
        Collapse.continuous_mk.comp ((a.continuous_collapse s).prodMk continuous_const)
      exact h1.continuousOn.congr fun x hx ↦ a.partialTransfer_of_mem s.2 hx

theorem partialTransfer_smul [SMulCommClass G ℝ V] {P P' : Z → Prop} (g : G)
    (hP : ∀ s, P' (g • s) ↔ P s) (x : OnePoint V) :
    a.partialTransfer P' (g • x) = g • a.partialTransfer P x := by
  rcases a.partialTransfer_cases P x with ⟨s, hs, hs', h⟩ | ⟨h', h⟩
  · rw [h, a.partialTransfer_of_mem ((hP s).2 hs) (a.smul_mem_ball g hs'), collapse, a.point_smul]
    exact congrArg (fun y ↦ Smash.mk y (Sum.inl (g • s)))
      (sphereBallMap_smul_smul a.norm_smul g 0 x)
  · rw [h, a.partialTransfer_of_notMem fun s hs hs' ↦ ?_]
    · exact (Smash.smul_base g).symm
    · have h1 := a.smul_mem_ball g⁻¹ hs'
      rw [inv_smul_smul] at h1
      exact h' _ ((hP _).1 (by rwa [smul_inv_smul])) h1

theorem partialTransfer_infty (P : Z → Prop) : a.partialTransfer P ∞ = Smash.base :=
  a.partialTransfer_of_notMem fun _ _ h ↦ by
    obtain ⟨v, -, hv⟩ := h
    exact OnePoint.coe_ne_infty v hv

variable [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace Z] [Finite Z]
  [FiniteDimensional ℝ V] [SMulCommClass G ℝ V]

/-- **The transfer map** `S^V ∧ A⁺ → S^V ∧ Z⁺` of a map `α : Z → A` of `G`-sets, for an embedding of
the finite `G`-set `Z` in `V`: `x ∧ t` is sent to `q_s(x) ∧ s` if `x` lies in the ball about a point
`s` with `α(s) = t`. -/
def fibreTransfer (α : EquivariantMap G Z A) :
    PointedEquivariantMap G (RepSuspension G V (AddBasepoint.smul_base (G := G) (Z := A)))
      (RepSuspension G V (AddBasepoint.smul_base (G := G) (Z := Z))) Smash.base Smash.base :=
  Smash.desc _ _ Smash.smul_base
    (fun x t ↦ Sum.elim (fun t ↦ a.partialTransfer (fun s ↦ α s = t) x) (fun _ ↦ Smash.base) t)
    (continuous_prod_of_discrete_right.2 fun t ↦ by
      rcases t with t | t
      · exact a.continuous_partialTransfer _
      · exact continuous_const)
    (fun g x t ↦ by
      rcases t with t | t
      · exact a.partialTransfer_smul g (fun s ↦ by rw [α.map_smul, smul_left_cancel_iff]) x
      · exact (Smash.smul_base g).symm)
    (fun t ↦ by
      rcases t with t | t
      · exact a.partialTransfer_infty _
      · rfl) fun _ ↦ rfl

theorem fibreTransfer_mk (α : EquivariantMap G Z A) (x : OnePoint V) (t : A) :
    (a.fibreTransfer α).1 (Smash.mk x (Sum.inl t)) = a.partialTransfer (fun s ↦ α s = t) x := rfl

omit [TopologicalSpace Z] [Finite Z] in
/-- The collapse onto the ball about a point which is fixed by `L`, as an `L`-map, is homotopic to
the identity. -/
theorem exists_collapse_homotopic_id {H : Subgroup G} {L : Subgroup H} {s : Z}
    (hs : ∀ l ∈ L, l • s = s) : ∃ q : PointedEquivariantMap L (OnePoint V) (OnePoint V) ∞ ∞,
      (∀ x, q.1 x = a.collapse s x) ∧ PointedEquivariantHomotopic q (.id L ∞) := by
  have hfix : ∀ h ∈ L.map H.subtype, h • a.point s = a.point s := by
    rintro _ ⟨h, hh, rfl⟩
    exact (a.point_smul _ s).symm.trans (congrArg a.point (hs h hh))
  have hsmul (l : L) (r : unitInterval) (x : OnePoint V) :
      sphereBallMap (a.point s) a.radius r (l • x) = l • sphereBallMap (a.point s) a.radius r x :=
    sphereBallMap_smul a.norm_smul hfix ⟨((l : H) : G), ⟨l, l.2, rfl⟩⟩ r x
  exact ⟨⟨⟨⟨a.collapse s, a.continuous_collapse s⟩, fun l x ↦ hsmul l 0 x⟩, rfl⟩, fun _ ↦ rfl, ⟨{
    toFun := fun p ↦ sphereBallMap (a.point s) a.radius p.1 p.2
    continuous_toFun := continuous_sphereBallMap (a.norm_point_le s) a.radius_pos a.radius_le
    map_zero_left := fun _ ↦ rfl
    map_one_left := sphereBallMap_one
    prop' := fun r l x ↦ hsmul l r x }, fun _ ↦ rfl⟩⟩

end Map

/-- The embedding of a `G`-subset. -/
def pullback {G : Type*} [Group G] {S Z V : Type*} [MulAction G S] [MulAction G Z]
    [NormedAddCommGroup V] [DistribMulAction G V] (a : SeparatedPoints G S V) (i : Z → S)
    (hi : Function.Injective i) (hG : ∀ (g : G) z, i (g • z) = g • i z) :
    SeparatedPoints G Z V where
  point z := a.point (i z)
  radius := a.radius
  point_smul g z := by rw [hG, a.point_smul]
  norm_point_le z := a.norm_point_le _
  radius_pos := a.radius_pos
  radius_le := a.radius_le
  separated z z' h := a.separated _ _ fun h' ↦ h (hi h')
  norm_smul := a.norm_smul

/-! ### The entries of the class of the transfer map -/

section Entries

variable {G : Type*} [Group G] {A Z V : Type*} [MulAction G A] [TopologicalSpace A]
  [DiscreteTopology A] [MulAction G Z] [TopologicalSpace Z] [DiscreteTopology Z] [Finite Z]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
  [SMulCommClass G ℂ V] (a : SeparatedPoints G Z V) (α : EquivariantMap G Z A)
  {H : Subgroup G} {t : A} (ht : ∀ h ∈ H, h • t = t) {L : Subgroup H} {s : Z}
  (hs : ∀ l ∈ L, l • s = s)

attribute [local instance] FiniteDimensional.complexToReal

/-- The class of the transfer map of `α` has the entry `1` at `(α(s), s)`. -/
theorem entryHom_fibreTransfer_eq_one (h : α s = t) :
    StableClasses.entryHom.{u} ht hs (stableClass (V := V) (.mk (a.fibreTransfer α))) =
      StableClasses.classOfMap _ _ (.id L _) := by
  obtain ⟨q, hq, hq'⟩ := a.exists_collapse_homotopic_id hs
  refine StableClasses.entryHom_eq_one ht hs _ q hq' fun x ↦ ?_
  rw [fibreTransfer_mk, hq]
  rcases a.partialTransfer_cases (fun s ↦ α s = t) x with ⟨s', hs', hx, h1⟩ | ⟨h1, h2⟩
  · by_cases hss : s' = s
    · subst hss
      exact .inl h1
    · exact .inr ⟨a.collapse_eq_infty fun hx' ↦ disjoint_left.1 (a.disjoint_ball hss) hx hx',
        _, s', hss, h1⟩
  · refine .inl (h2.trans ?_)
    rw [a.collapse_eq_infty (h1 s h)]
    exact (Smash.mk_left _).symm

/-- The class of the transfer map of `α` has the entry `0` at `(t, s)` for `t ≠ α(s)`. -/
theorem entryHom_fibreTransfer_eq_zero (h : α s ≠ t) :
    StableClasses.entryHom.{u} ht hs (stableClass (V := V) (.mk (a.fibreTransfer α))) = 0 := by
  refine StableClasses.entryHom_eq_zero ht hs _ fun x ↦ ?_
  rw [fibreTransfer_mk]
  rcases a.partialTransfer_cases (fun s ↦ α s = t) x with ⟨s', hs', hx, h1⟩ | ⟨h1, h2⟩
  · exact .inr ⟨_, s', fun h2 ↦ h (h2 ▸ hs'), h1⟩
  · exact .inl h2

end Entries

end SeparatedPoints

/-! ### The class of the transfer map -/

namespace StableClasses

variable {G : Type*} [Group G] {A B P Z Z' : Type*} [MulAction G A] [TopologicalSpace A]
  [DiscreteTopology A] [MulAction G B] [TopologicalSpace B] [DiscreteTopology B]
  [MulAction G P] [TopologicalSpace P] [DiscreteTopology P] [Finite P] [MulAction G Z]
  [TopologicalSpace Z] [DiscreteTopology Z] [Finite Z] [MulAction G Z'] [TopologicalSpace Z']
  [DiscreteTopology Z'] [Finite Z']

attribute [local instance] FiniteDimensional.complexToReal

/-- **The transfer** `α^! ∈ ω₀ᴳ(A⁺; Z⁺)` of a map `α : Z → A` of finite `G`-sets: the class of the
transfer map for the embedding of `Z` in the permutation representation `ℂ^Z`. -/
def transferOf (α : EquivariantMap G Z A) :
    StableClasses (AddBasepoint.smul_base (G := G) (Z := A))
      (AddBasepoint.smul_base (G := G) (Z := Z)) :=
  stableClass (V := SetRep Z) (.mk ((setPoints G Z).fibreTransfer α))

variable [Finite G]

/-- **The transfer does not depend on the embedding.** -/
theorem _root_.TopComb.SeparatedPoints.stableClass_fibreTransfer [Finite A] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
    [SMulCommClass G ℂ V] (a : SeparatedPoints G Z V) (α : EquivariantMap G Z A) :
    stableClass (V := V) (.mk (a.fibreTransfer α)) = transferOf α := by
  refine ext_entryHom.{0} fun H t ht L s hs ↦ ?_
  by_cases h : α s = t
  · rw [transferOf, a.entryHom_fibreTransfer_eq_one α _ _ h,
      (setPoints G Z).entryHom_fibreTransfer_eq_one α _ _ h]
  · rw [transferOf, a.entryHom_fibreTransfer_eq_zero α _ _ h,
      (setPoints G Z).entryHom_fibreTransfer_eq_zero α _ _ h]

/-- **The transfer of an injective map** `α : Z → A` is the class of the map `A⁺ → Z⁺` which is
inverse to `α` on the image of `α` and sends the other points to the base point. -/
theorem transferOf_injective [Finite A] (α : EquivariantMap G Z A)
    (c : PointedEquivariantMap G (AddBasepoint A) (AddBasepoint Z) (Sum.inr ()) (Sum.inr ()))
    (hc : ∀ s, c.1 (Sum.inl (α s)) = Sum.inl s)
    (hc' : ∀ t, (∀ s, α s ≠ t) → c.1 (Sum.inl t) = Sum.inr ()) :
    transferOf α = classOfMap _ _ c := by
  refine ext_entryHom.{0} fun H t ht L s hs ↦ ?_
  rw [← stableClass_mk_repSmashMap _ _ (V := SetRep Z) c]
  by_cases h : α s = t
  · rw [transferOf, (setPoints G Z).entryHom_fibreTransfer_eq_one α _ _ h]
    refine (entryHom_eq_one _ _ _ (.id _ _) (.refl _) fun x ↦ .inl ?_).symm
    subst h
    exact congrArg (Smash.mk x) (hc s)
  · rw [transferOf, (setPoints G Z).entryHom_fibreTransfer_eq_zero α _ _ h]
    refine (entryHom_eq_zero _ _ _ fun x ↦ ?_).symm
    by_cases h1 : ∃ s', α s' = t
    · obtain ⟨s', rfl⟩ := h1
      exact .inr ⟨x, s', fun h' ↦ h (h' ▸ rfl), congrArg (Smash.mk x) (hc s')⟩
    · exact .inl ((congrArg (Smash.mk x) (hc' t fun s' hs' ↦ h1 ⟨s', hs'⟩)).trans
        (Smash.mk_right x))

/-- The transfer of the identity is the class of the identity. -/
theorem transferOf_id : transferOf (EquivariantMap.id G Z) = classOfMap _ _ (.id G _) :=
  transferOf_injective _ _ (fun _ ↦ rfl) fun t ht ↦ (ht t rfl).elim

/-- **Transfers are functorial**: `(α ∘ α')^! = α'^! ∘ α^!`. The component of the composite of the
transfer maps at a pair `(α(α'(s)), s)` is the composite of two collapse maps. -/
theorem transferOf_comp [Finite A] (α : EquivariantMap G Z A) (α' : EquivariantMap G Z' Z) :
    transferOf (α.comp α') = compose (transferOf α') (transferOf α) := by
  let a := (setPoints G (Z ⊕ Z')).pullback (Sum.inl : Z → Z ⊕ Z') Sum.inl_injective fun _ _ ↦ rfl
  let b := (setPoints G (Z ⊕ Z')).pullback (Sum.inr : Z' → Z ⊕ Z') Sum.inr_injective fun _ _ ↦ rfl
  rw [← a.stableClass_fibreTransfer α, ← b.stableClass_fibreTransfer α',
    ← b.stableClass_fibreTransfer (α.comp α'), compose_stableClass, composeRep_mk]
  refine ext_entryHom.{0} fun H t ht L s hs ↦ ?_
  have hsub (z : Z) (x : OnePoint (SetRep (Z ⊕ Z'))) (hz : α z = t) (hx : x ∈ a.ball z) :
      ((b.fibreTransfer α').comp (a.fibreTransfer α)).1 (Smash.mk x (Sum.inl t)) =
        b.partialTransfer (fun s ↦ α' s = z) (a.collapse z x) :=
    congrArg (b.fibreTransfer α').1 (a.partialTransfer_of_mem hz hx)
  have hbase (x : OnePoint (SetRep (Z ⊕ Z'))) (hx : ∀ z, α z = t → x ∉ a.ball z) :
      ((b.fibreTransfer α').comp (a.fibreTransfer α)).1 (Smash.mk x (Sum.inl t)) = Smash.base :=
    (congrArg (b.fibreTransfer α').1 (a.partialTransfer_of_notMem hx)).trans
      (b.fibreTransfer α').2
  by_cases h : α (α' s) = t
  · rw [b.entryHom_fibreTransfer_eq_one (α.comp α') _ _ h]
    have hs' (l) (hl : l ∈ L) : l • α' s = α' s :=
      (α'.map_smul (l : G) s).symm.trans (congrArg α' (hs l hl))
    obtain ⟨q, hq, hq'⟩ := b.exists_collapse_homotopic_id hs
    obtain ⟨r, hr, hr'⟩ := a.exists_collapse_homotopic_id hs'
    refine (entryHom_eq_one _ _ _ (q.comp r) (hq'.comp hr') fun x ↦ ?_).symm
    change _ = Smash.mk (q.1 (r.1 x)) _ ∨ q.1 (r.1 x) = ∞ ∧ _
    rw [hq, hr]
    by_cases hx : ∃ z, α z = t ∧ x ∈ a.ball z
    · obtain ⟨z, hz, hx⟩ := hx
      rw [hsub z x hz hx]
      by_cases hzs : z = α' s
      · subst hzs
        rcases b.partialTransfer_cases (fun s' ↦ α' s' = α' s) (a.collapse (α' s) x) with
          ⟨s', -, hy, h1⟩ | ⟨h1, h2⟩
        · by_cases hss : s' = s
          · subst hss
            exact .inl h1
          · exact .inr ⟨b.collapse_eq_infty fun hy' ↦
              disjoint_left.1 (b.disjoint_ball hss) hy hy', _, s', hss, h1⟩
        · refine .inl (h2.trans ?_)
          rw [b.collapse_eq_infty (h1 s rfl)]
          exact (Smash.mk_left _).symm
      · have hy : b.collapse s (a.collapse (α' s) x) = ∞ := by
          rw [a.collapse_eq_infty fun hx' ↦ disjoint_left.1 (a.disjoint_ball hzs) hx hx']
          rfl
        rcases b.partialTransfer_cases (fun s' ↦ α' s' = z) (a.collapse z x) with
          ⟨s', hs', -, h1⟩ | ⟨-, h2⟩
        · exact .inr ⟨hy, _, s', fun h3 ↦ hzs (h3 ▸ hs').symm, h1⟩
        · refine .inl (h2.trans ?_)
          rw [hy]
          exact (Smash.mk_left _).symm
    · have hx' : ∀ z, α z = t → x ∉ a.ball z := fun z hz hz' ↦ hx ⟨z, hz, hz'⟩
      refine .inl ((hbase x hx').trans ?_)
      rw [a.collapse_eq_infty (hx' _ h)]
      exact (Smash.mk_left _).symm
  · rw [b.entryHom_fibreTransfer_eq_zero (α.comp α') _ _ h]
    refine (entryHom_eq_zero _ _ _ fun x ↦ ?_).symm
    by_cases hx : ∃ z, α z = t ∧ x ∈ a.ball z
    · obtain ⟨z, hz, hx⟩ := hx
      rw [hsub z x hz hx]
      rcases b.partialTransfer_cases (fun s' ↦ α' s' = z) (a.collapse z x) with
        ⟨s', hs', -, h1⟩ | ⟨-, h2⟩
      · refine .inr ⟨_, s', fun h3 ↦ h ?_, h1⟩
        rw [← h3, hs', hz]
      · exact .inl h2
    · exact .inl (hbase x fun z hz hz' ↦ hx ⟨z, hz, hz'⟩)

omit [DiscreteTopology P] in
/-- **Transfers and pullbacks**: for a pullback square of finite `G`-sets with
`α ∘ β' = β ∘ α' : P → A`, `β' : P → Z`, `α' : P → B`, one has `α^! ∘ β₊ = β'₊ ∘ α'^!`. -/
theorem transferOf_pullback [Finite B] (α : EquivariantMap G Z A)
    (β : EquivariantMap G B A) (α' : EquivariantMap G P B) (β' : EquivariantMap G P Z)
    (hcomm : ∀ p, α (β' p) = β (α' p)) (hex : ∀ b s, α s = β b → ∃ p, α' p = b ∧ β' p = s)
    (hinj : ∀ p p', α' p = α' p' → β' p = β' p' → p = p') :
    compose (transferOf α) (classOfMap _ _ (AddBasepoint.map β)) =
      compose (classOfMap _ _ (AddBasepoint.map β')) (transferOf α') := by
  rw [compose_classOfMap, classOfMap_compose, transferOf, transferOf, map_stableClass_of,
    map_stableClass_of, repClassesMap_mk, repClassesMap_mk]
  let a := setPoints G Z
  let b := setPoints G P
  let I := repSmashMap (AddBasepoint.smul_base (G := G) (Z := Z))
    (AddBasepoint.smul_base (G := G) (Z := Z)) (SetRep Z) (.id G _)
  let K := repSmashMap (AddBasepoint.smul_base (G := G) (Z := P))
    (AddBasepoint.smul_base (G := G) (Z := Z)) (SetRep P) (AddBasepoint.map β')
  refine ext_entryHom.{0} fun H t ht L s hs ↦ ?_
  have hl (x : OnePoint (SetRep Z)) :
      (∃ s', α s' = β t ∧ x ∈ a.ball s' ∧ I.1 (a.partialTransfer (fun s ↦ α s = β t) x) =
        Smash.mk (a.collapse s' x) (Sum.inl s')) ∨ (∀ s', α s' = β t → x ∉ a.ball s') ∧
          I.1 (a.partialTransfer (fun s ↦ α s = β t) x) = Smash.base :=
    (a.partialTransfer_cases (fun s ↦ α s = β t) x).imp
      (fun ⟨s', h1, h2, h3⟩ ↦ ⟨s', h1, h2, congrArg I.1 h3⟩)
      fun ⟨h1, h2⟩ ↦ ⟨h1, (congrArg I.1 h2).trans I.2⟩
  have hr (x : OnePoint (SetRep P)) :
      (∃ p, α' p = t ∧ x ∈ b.ball p ∧ K.1 (b.partialTransfer (fun p ↦ α' p = t) x) =
        Smash.mk (b.collapse p x) (Sum.inl (β' p))) ∨ (∀ p, α' p = t → x ∉ b.ball p) ∧
          K.1 (b.partialTransfer (fun p ↦ α' p = t) x) = Smash.base :=
    (b.partialTransfer_cases (fun p ↦ α' p = t) x).imp
      (fun ⟨p, h1, h2, h3⟩ ↦ ⟨p, h1, h2, congrArg K.1 h3⟩)
      fun ⟨h1, h2⟩ ↦ ⟨h1, (congrArg K.1 h2).trans K.2⟩
  by_cases h : α s = β t
  · obtain ⟨p, hp, rfl⟩ := hex t s h
    -- the entries at `(t, β'(p))`, `t = α'(p)`
    have hpL (l) (hl : l ∈ L) : l • p = p := by
      refine hinj _ _ ?_ ?_
      · exact (α'.map_smul (l : G) p).trans
          ((congrArg ((l : G) • ·) hp).trans ((ht l l.2).trans hp.symm))
      · exact (β'.map_smul (l : G) p).trans (hs l hl)
    obtain ⟨q, hq, hq'⟩ := a.exists_collapse_homotopic_id hs
    obtain ⟨r, hr₁, hr'⟩ := b.exists_collapse_homotopic_id hpL
    refine (entryHom_eq_one ht hs _ q hq' fun x ↦ ?_).trans
      (entryHom_eq_one ht hs _ r hr' fun x ↦ ?_).symm
    · rw [hq]
      rcases hl x with ⟨s', hs', hx, h1⟩ | ⟨h1, h2⟩
      · by_cases hss : s' = β' p
        · subst hss
          exact .inl h1
        · exact .inr ⟨a.collapse_eq_infty fun hx' ↦
            disjoint_left.1 (a.disjoint_ball hss) hx hx', _, s', hss, h1⟩
      · refine .inl (h2.trans ?_)
        rw [a.collapse_eq_infty (h1 _ h)]
        exact (Smash.mk_left _).symm
    · rw [hr₁]
      rcases hr x with ⟨p', hp', hx, h1⟩ | ⟨h1, h2⟩
      · by_cases hss : p' = p
        · subst hss
          exact .inl h1
        · exact .inr ⟨b.collapse_eq_infty fun hx' ↦
            disjoint_left.1 (b.disjoint_ball hss) hx hx', _, β' p',
              fun h3 ↦ hss (hinj _ _ (hp'.trans hp.symm) h3), h1⟩
      · refine .inl (h2.trans ?_)
        rw [b.collapse_eq_infty (h1 _ hp)]
        exact (Smash.mk_left _).symm
  · refine (entryHom_eq_zero ht hs _ fun x ↦ ?_).trans (entryHom_eq_zero ht hs _ fun x ↦ ?_).symm
    · rcases hl x with ⟨s', hs', -, h1⟩ | ⟨-, h2⟩
      · exact .inr ⟨_, s', fun h3 ↦ h (h3 ▸ hs'), h1⟩
      · exact .inl h2
    · rcases hr x with ⟨p, hp, -, h1⟩ | ⟨-, h2⟩
      · exact .inr ⟨_, β' p, fun h3 ↦ h (by rw [← h3, hcomm, hp]), h1⟩
      · exact .inl h2

end StableClasses

end TopComb
