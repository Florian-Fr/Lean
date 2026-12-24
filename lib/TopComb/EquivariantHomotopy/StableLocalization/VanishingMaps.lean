module

public import TopComb.EquivariantHomotopy.StableLocalization.TotalGroups
public import TopComb.EquivariantHomotopy.Suspension.RepresentationComplex
public import TopComb.GCW.BorelCofibration
public import TopComb.GCW.CellAttachmentHomotopy
public import TopComb.GCW.RelSubcomplex
public import TopComb.GCW.Whitehead
import Mathlib.Analysis.Complex.Tietze

/-!
# Equivariant maps into representations which vanish exactly on a subcomplex

Let `G` be a finite group, `S` a class of complex representations which contains `0` and is closed
under direct sums and isomorphisms, given as a submonoid of `TopComb.ComplexRepClass G`, and let
`(X, A)` be a relative `G`-complex of finite dimension such that the isotropy group of each point
outside of `A` fixes a non-zero vector in a representation of `S`. Then there are `V ∈ S` and a
`G`-map `X → V` with zero set `A` (`TopComb.RelGCWComplex.exists_equivariantMap_zeroSet`). The map
is constructed by induction over the skeleta.

The set `X^S` of the localization theorem (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
p. 194) is the set of points whose isotropy group fixes only the zero vector in the representations
of `S` (`TopComb.localizedSet`); equivalently, its orbits have no `G`-map into `V ∖ {0}` with
`V ∈ S` (`TopComb.notMem_localizedSet_iff`). For the class of all representations without trivial
summand it is the fixed point set `X^G` (`TopComb.localizedSet_withoutTrivialSummand`). In a pointed
`G`-complex the union of `X^S` and the base point is a subcomplex
(`TopComb.isSubcomplex_localizedSet`).
-/

@[expose] public section

noncomputable section

open Set Topology TauCeti

universe u v

namespace TopComb

/-! ### Multiples of a representation -/

namespace ComplexRep

variable {G : Type v} [Group G]

/-- The direct sum `V ⊕ ⋯ ⊕ V` of `n` copies of a representation. -/
def copies (V : ComplexRep G) : ℕ → ComplexRep G
  | 0 => .zero G
  | n + 1 => (V.copies n).prod V

theorem mk_copies (V : ComplexRep G) (n : ℕ) :
    ComplexRepClass.mk (V.copies n) = n • ComplexRepClass.mk V := by
  induction n with
  | zero => rw [zero_nsmul, copies, ComplexRepClass.mk_zero]
  | succ n ih => rw [succ_nsmul, copies, ComplexRepClass.mk_prod, ih]

/-- The group acts on a representation of finite dimension by continuous maps. -/
instance (V : ComplexRep G) : ContinuousConstSMul G V :=
  ⟨fun g ↦ (DistribSMul.toLinearMap ℂ V g).continuous_of_finiteDimensional⟩

end ComplexRep

/-! ### Extension over cells -/

section Cells

variable {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G] {X : Type u}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **Extension over cells without new zeros.** Let `B` be obtained from `A` by attaching cells
whose isotropy groups fix a non-zero vector of `W`, and let `u : A → V` be a `G`-map with zero set
`D`. Then there is a `G`-map `B → V ⊕ W` with zero set `D`. -/
theorem GCellAttachment.exists_extend_zeroSet {A B D : Set X} {n : ℕ}
    (c : GCellAttachment.{u, v, u} G A B n) (hA : IsClosed A) (hDA : D ⊆ A) (V W : ComplexRep G)
    (hW : ∀ j, ∃ w : W, w ≠ 0 ∧ ∀ g ∈ c.isotropy j, g • w = w) (u : X → V)
    (hu : ContinuousOn u A) (huG : ∀ (g : G), ∀ x ∈ A, u (g • x) = g • u x)
    (hu0 : ∀ x ∈ A, u x = 0 ↔ x ∈ D) :
    ∃ u' : X → V.prod W, ContinuousOn u' B ∧ (∀ (g : G), ∀ x ∈ B, u' (g • x) = g • u' x) ∧
      ∀ x ∈ B, u' x = 0 ↔ x ∈ D := by
  choose w hw0 hwG using hW
  -- the extension of `u` over the cells
  have hex : ∀ j, ∃ k : C(CubeDisk n, repFixed V (c.isotropy j)),
      ∀ x : CubeDisk n, ‖(x : Fin n → ℝ)‖ = 1 → (k x : V) = u (c.charMap j x) := by
    intro j
    have hs : IsClosed {x : CubeDisk n | ‖(x : Fin n → ℝ)‖ = 1} :=
      isClosed_eq continuous_subtype_val.norm continuous_const
    let f : C({x : CubeDisk n | ‖(x : Fin n → ℝ)‖ = 1}, repFixed V (c.isotropy j)) :=
      ⟨fun x ↦ ⟨u (c.charMap j x), fun g hg ↦ by
          rw [← huG g _ (c.charMap_mem_base j x x.2), c.smul_charMap j g hg]⟩,
        (hu.comp_continuous ((c.charMap j).continuous.comp continuous_subtype_val)
          fun x ↦ c.charMap_mem_base j x x.2).subtype_mk _⟩
    have : TietzeExtension (repFixed V (c.isotropy j)) := TietzeExtension.of_tvs ℝ
    obtain ⟨k, hk⟩ := f.exists_restrict_eq hs
    exact ⟨k, fun x hx ↦ congrArg Subtype.val (DFunLike.congr_fun hk ⟨x, hx⟩)⟩
  choose k hk using hex
  let a : Unit × X → V.prod W := fun p ↦ ((u p.2, 0) : V × W)
  let κ : c.ι → C(Unit × CubeDisk n, V.prod W) := fun j ↦
    ⟨fun p ↦ (((k j p.2 : V), ((1 - ‖(p.2 : Fin n → ℝ)‖ : ℝ) : ℂ) • w j) : V × W),
      ((continuous_subtype_val.comp ((k j).continuous.comp continuous_snd)).prodMk
        ((Complex.continuous_ofReal.comp (continuous_const.sub
          (continuous_subtype_val.comp continuous_snd).norm)).smul continuous_const))⟩
  have : ContinuousSMul G (V.prod W) := continuousSMul_of_discreteTopology G _
  have ha : ContinuousOn a (univ ×ˢ A) :=
    (hu.comp continuous_snd.continuousOn fun p (hp : p ∈ univ ×ˢ A) ↦ hp.2).prodMk
      continuousOn_const
  obtain ⟨F, hF, hFG, hFA, hFc⟩ := c.exists_extend_prod (W := Unit) (Y := V.prod W) hA a ha
    (fun g _ x hx ↦ Prod.ext (huG g x hx) (smul_zero g).symm) κ
    (fun j g hg p ↦ Prod.ext ((k j p.2).2 g hg) (by
      change g • (_ : ℂ) • w j = (_ : ℂ) • w j
      rw [smul_comm, hwG j g hg]))
    fun j _ x hx ↦ Prod.ext (hk j x hx) (by
      change ((1 - ‖(x : Fin n → ℝ)‖ : ℝ) : ℂ) • w j = 0
      rw [hx, sub_self, Complex.ofReal_zero, zero_smul])
  refine ⟨fun x ↦ F ((), x), hF.comp (continuous_const.prodMk continuous_id).continuousOn
    fun x hx ↦ ⟨trivial, hx⟩, fun g x hx ↦ hFG g () x hx, fun x hx ↦ ?_⟩
  change F ((), x) = 0 ↔ x ∈ D
  by_cases hxA : x ∈ A
  · rw [hFA () x hxA, ← hu0 x hxA]
    exact ⟨fun h ↦ congrArg Prod.fst h, fun h ↦ Prod.ext h rfl⟩
  · refine iff_of_false ?_ fun h ↦ hxA (hDA h)
    obtain ⟨j, g, y, hy, rfl⟩ := c.exists_eq x hx hxA
    rw [hFc, smul_eq_zero_iff_eq]
    intro h
    have h1 : ((1 - ‖(y : Fin n → ℝ)‖ : ℝ) : ℂ) • w j = 0 := congrArg Prod.snd h
    rcases smul_eq_zero.1 h1 with h2 | h2
    · rw [Complex.ofReal_eq_zero, sub_eq_zero] at h2
      exact hy.ne h2.symm
    · exact hw0 j h2

namespace RelGCWComplex

variable {C D : Set X}

/-- **Equivariant maps into multiples of a representation.** Let `(C, D)` be a relative `G`-complex
and `V` a representation in which the isotropy group of each cell fixes a non-zero vector. For each
`n` there is a `G`-map from the skeleton `X_{n-1}` to `V ⊕ ⋯ ⊕ V`, `n` summands, with zero set
`D`. -/
theorem exists_map_copies_zeroSet (K : RelGCWComplex G C D) (V : ComplexRep G)
    (hV : ∀ n (j : K.cell n), ∃ v : V, v ≠ 0 ∧ ∀ g ∈ K.isotropy n j, g • v = v) (n : ℕ) :
    ∃ u : X → V.copies n, ContinuousOn u (K.skeletonLT n) ∧
      (∀ (g : G), ∀ x ∈ K.skeletonLT n, u (g • x) = g • u x) ∧
      ∀ x ∈ K.skeletonLT n, u x = 0 ↔ x ∈ D := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ 0, continuousOn_const, fun g _ _ ↦ (smul_zero g).symm, fun x hx ↦ ?_⟩
    rw [K.skeletonLT_zero] at hx
    exact iff_of_true rfl hx
  | succ n ih =>
    obtain ⟨u, hu, huG, hu0⟩ := ih
    exact (K.cells n).exists_extend_zeroSet (K.isClosed_skeletonLT n) (K.base_subset_skeletonLT n)
      _ V (hV n) u hu huG hu0

end RelGCWComplex

end Cells

/-! ### The set `X^S` -/

section LocalizedSet

variable {G : Type v} [Group G] (S : AddSubmonoid (ComplexRepClass G))

/-- The set of the subgroups `H` which fix a non-zero vector in some representation of the class
`S`. These are the subgroups `H` for which there is a `G`-map from `G/H` to `V ∖ {0}`, `V ∈ S`. -/
def movableSubgroups : Set (Subgroup G) :=
  {H | ∃ V : ComplexRep G, ComplexRepClass.mk V ∈ S ∧ ∃ v : V, v ≠ 0 ∧ ∀ g ∈ H, g • v = v}

/-- For a finite group there is one representation `V ∈ S` in which all these subgroups fix a
non-zero vector. -/
theorem exists_common_rep [Finite G] : ∃ V : ComplexRep G, ComplexRepClass.mk V ∈ S ∧
    ∀ H ∈ movableSubgroups S, ∃ v : V, v ≠ 0 ∧ ∀ g ∈ H, g • v = v := by
  refine Set.Finite.induction_on_subset (motive := fun T _ ↦ ∃ V : ComplexRep G,
    ComplexRepClass.mk V ∈ S ∧ ∀ H ∈ T, ∃ v : V, v ≠ 0 ∧ ∀ g ∈ H, g • v = v)
      (movableSubgroups S) (Set.toFinite _) ?_ ?_
  · exact ⟨.zero G, S.zero_mem, fun H hH ↦ hH.elim⟩
  · rintro H T ⟨W, hW, w, hw0, hwH⟩ - - ⟨V, hV, h⟩
    refine ⟨V.prod W, S.add_mem hV hW, ?_⟩
    rintro H' (rfl | hH')
    · exact ⟨((0, w) : V × W), fun h0 ↦ hw0 (congrArg Prod.snd h0),
        fun g hg ↦ Prod.ext (smul_zero g) (hwH g hg)⟩
    · obtain ⟨v, hv0, hvH⟩ := h H' hH'
      exact ⟨((v, 0) : V × W), fun h0 ↦ hv0 (congrArg Prod.fst h0),
        fun g hg ↦ Prod.ext (hvH g hg) (smul_zero g)⟩

/-- **The set `X^S`** of the localization theorem (T. tom Dieck, *Transformation Groups*, p. 194):
the points whose isotropy group fixes only the zero vector in the representations of the class
`S`. -/
def localizedSet (X : Type u) [MulAction G X] : Set X :=
  {x | MulAction.stabilizer G x ∉ movableSubgroups S}

variable {S} {X : Type u} [MulAction G X]

/-- **The complement `X(S)` of `X^S`** consists of the orbits which can be mapped equivariantly into
`V ∖ {0}` for a representation `V` of the class `S` (T. tom Dieck, *Transformation Groups*,
p. 194). -/
theorem notMem_localizedSet_iff [Finite G] [TopologicalSpace X] [T1Space X] {x : X} :
    x ∉ localizedSet S X ↔ ∃ V : ComplexRep G, ComplexRepClass.mk V ∈ S ∧
      ∃ u : EquivariantMap G (MulAction.orbit G x) V, ∀ y, u y ≠ 0 := by
  rw [localizedSet, mem_ofPred_eq, not_not]
  constructor
  · rintro ⟨V, hV, v, hv0, hv⟩
    refine ⟨V, hV, ?_⟩
    have : Finite (MulAction.orbit G x) := Set.finite_range _
    have hwd : ∀ g g' : G, g • x = g' • x → g • v = g' • v := fun g g' h ↦ by
      rw [← inv_smul_eq_iff, smul_smul]
      refine hv _ ?_
      rw [MulAction.mem_stabilizer_iff, mul_smul, h, inv_smul_smul]
    let f : MulAction.orbit G x → V := fun y ↦ y.2.choose • v
    have hf : ∀ (y : MulAction.orbit G x) (g : G), g • x = y → f y = g • v := fun y g h ↦
      hwd _ _ (y.2.choose_spec.trans h.symm)
    refine ⟨⟨⟨f, continuous_of_discreteTopology⟩, fun g y ↦ ?_⟩, fun y h ↦ hv0 ?_⟩
    · obtain ⟨g', hg'⟩ := y.2
      refine (hf (g • y) (g * g') ?_).trans ((mul_smul g g' v).trans ?_)
      · rw [mul_smul]
        exact congrArg (g • ·) hg'
      · exact congrArg (g • ·) (hf y g' hg').symm
    · exact (smul_eq_zero_iff_eq _).1 h
  · rintro ⟨V, hV, u, hu⟩
    refine ⟨V, hV, u ⟨x, MulAction.mem_orbit_self x⟩, hu _, fun g hg ↦ ?_⟩
    rw [← u.map_smul]
    exact congrArg u (Subtype.ext hg)

theorem smul_mem_localizedSet (g : G) {x : X} (hx : x ∈ localizedSet S X) :
    g • x ∈ localizedSet S X := by
  rintro ⟨V, hV, v, hv0, hv⟩
  refine hx ⟨V, hV, g⁻¹ • v, (smul_eq_zero_iff_eq _).not.2 hv0, fun h hh ↦ ?_⟩
  have h1 : (g * h * g⁻¹) • v = v := hv _ (by
    rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_smul, mul_smul,
      MulAction.mem_stabilizer_iff.1 hh])
  rw [smul_smul, eq_inv_smul_iff, smul_smul, ← mul_assoc]
  exact h1

/-- If the whole group fixes a non-zero vector in a representation of `S`, then `X^S` is empty. -/
theorem localizedSet_eq_empty (h : ⊤ ∈ movableSubgroups S) : localizedSet S X = ∅ := by
  obtain ⟨V, hV, v, hv0, hv⟩ := h
  exact eq_empty_of_forall_notMem fun x hx ↦ hx ⟨V, hV, v, hv0, fun g _ ↦ hv g trivial⟩

/-! ### Representations without trivial summand -/

variable (G) in
/-- **The class of the representations without trivial summand**: `V^G = 0`. -/
def withoutTrivialSummand : AddSubmonoid (ComplexRepClass G) where
  carrier := {n | ∃ V : ComplexRep G, ComplexRepClass.mk V = n ∧
    ∀ v : V, (∀ g : G, g • v = v) → v = 0}
  zero_mem' := ⟨.zero G, rfl, fun _ _ ↦ Subsingleton.elim _ _⟩
  add_mem' := by
    rintro _ _ ⟨U, rfl, hU⟩ ⟨V, rfl, hV⟩
    exact ⟨U.prod V, rfl, fun p hp ↦ Prod.ext (hU _ fun g ↦ congrArg Prod.fst (hp g))
      (hV _ fun g ↦ congrArg Prod.snd (hp g))⟩

theorem mk_mem_withoutTrivialSummand {V : ComplexRep G} :
    ComplexRepClass.mk V ∈ withoutTrivialSummand G ↔ ∀ v : V, (∀ g : G, g • v = v) → v = 0 := by
  refine ⟨?_, fun h ↦ ⟨V, rfl, h⟩⟩
  rintro ⟨U, hU, h⟩ v hv
  obtain ⟨e, he⟩ := ComplexRepClass.mk_eq_mk_iff.1 hU
  rw [← e.apply_symm_apply v, h (e.symm v) fun g ↦ e.injective (by
    rw [he, e.apply_symm_apply, hv]), map_zero]

/-- The space of the functions `ι → ℂ` with sum zero. -/
def sumZeroSubmodule (ι : Type) [Fintype ι] : Submodule ℂ (ι → ℂ) where
  carrier := {f | ∑ i, f i = 0}
  zero_mem' := Finset.sum_const_zero
  add_mem' {f f'} hf hf' := by
    change ∑ i, (f i + f' i) = 0
    rw [Finset.sum_add_distrib, show ∑ i, f i = 0 from hf, show ∑ i, f' i = 0 from hf', add_zero]
  smul_mem' c f hf := by
    change ∑ i, c * f i = 0
    rw [← Finset.mul_sum, show ∑ i, f i = 0 from hf, mul_zero]

/-- The action of `G` on the functions with sum zero on a finite `G`-set. -/
instance (ι : Type) [Fintype ι] [MulAction G ι] : DistribMulAction G (sumZeroSubmodule ι) where
  smul g f := ⟨fun i ↦ f.1 (g⁻¹ • i), (Equiv.sum_comp (MulAction.toPerm g⁻¹) f.1).trans f.2⟩
  one_smul f := Subtype.ext (funext fun i ↦ by
    change f.1 ((1 : G)⁻¹ • i) = f.1 i
    rw [inv_one, one_smul])
  mul_smul g g' f := Subtype.ext (funext fun i ↦ by
    change f.1 ((g * g')⁻¹ • i) = f.1 (g'⁻¹ • g⁻¹ • i)
    rw [mul_inv_rev, mul_smul])
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

instance (ι : Type) [Fintype ι] [MulAction G ι] : SMulCommClass G ℂ (sumZeroSubmodule ι) :=
  ⟨fun _ _ _ ↦ rfl⟩

variable (G) in
/-- The representation on the functions with sum zero on a finite `G`-set. -/
def sumZeroRep (ι : Type) [Fintype ι] [MulAction G ι] : ComplexRep G := ⟨sumZeroSubmodule ι⟩

/-- For a transitive `G`-set the functions with sum zero have no trivial summand. -/
theorem mk_sumZeroRep_mem (ι : Type) [Fintype ι] [MulAction G ι] [MulAction.IsPretransitive G ι] :
    ComplexRepClass.mk (sumZeroRep G ι) ∈ withoutTrivialSummand G := by
  refine mk_mem_withoutTrivialSummand.2 fun f hf ↦ ?_
  have h1 : ∀ i j, f.1 i = f.1 j := by
    intro i j
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G i j
    have h2 : f.1 (g⁻¹ • g • i) = f.1 (g • i) := congrArg (fun f : sumZeroSubmodule ι ↦ f.1 (g • i))
      (hf g)
    rwa [inv_smul_smul] at h2
  refine Subtype.ext (funext fun i ↦ ?_)
  have h2 : ∑ j, f.1 j = 0 := f.2
  rw [Finset.sum_congr rfl fun j _ ↦ h1 j i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_eq_zero, Nat.cast_eq_zero, Fintype.card_eq_zero_iff] at h2
  exact h2.resolve_left fun h ↦ h.false i

/-- **Each proper subgroup of a finite group fixes a non-zero vector in a representation without
trivial summand.** -/
theorem mem_movableSubgroups_withoutTrivialSummand [Finite G] {H : Subgroup G} :
    H ∈ movableSubgroups (withoutTrivialSummand G) ↔ H ≠ ⊤ := by
  classical
  constructor
  · rintro ⟨V, hV, v, hv0, hv⟩ rfl
    exact hv0 (mk_mem_withoutTrivialSummand.1 hV v fun g ↦ hv g trivial)
  · intro hH
    let e : Fin (Nat.card (G ⧸ H)) ≃ G ⧸ H := (Finite.equivFin (G ⧸ H)).symm
    let : MulAction G (Fin (Nat.card (G ⧸ H))) := e.mulAction G
    have he : ∀ (g : G) i, e (g • i) = g • e i := fun g i ↦ e.apply_symm_apply _
    have : MulAction.IsPretransitive G (Fin (Nat.card (G ⧸ H))) := ⟨fun i j ↦ by
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (e i) (e j)
      exact ⟨g, e.injective ((he g i).trans hg)⟩⟩
    refine ⟨sumZeroRep G (Fin (Nat.card (G ⧸ H))), mk_sumZeroRep_mem _, ?_⟩
    let i₀ := e.symm ((1 : G) : G ⧸ H)
    let f : Fin (Nat.card (G ⧸ H)) → ℂ := fun i ↦ (if i = i₀ then (Nat.card (G ⧸ H) : ℂ) else 0) - 1
    refine ⟨⟨f, ?_⟩, ?_, ?_⟩
    · change ∑ i, ((if i = i₀ then (Nat.card (G ⧸ H) : ℂ) else 0) - 1) = 0
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one, sub_self]
    · intro h
      obtain ⟨g, hg⟩ : ∃ g, g ∉ H := by
        by_contra h'
        push Not at h'
        exact hH ((Subgroup.eq_top_iff' H).2 h')
      have h1 : e.symm ((g : G) : G ⧸ H) ≠ i₀ := fun h1 ↦ hg (by
        have h2 := QuotientGroup.eq.1 (e.symm.injective h1)
        rw [mul_one] at h2
        exact inv_mem_iff.1 h2)
      have h2 : f (e.symm ((g : G) : G ⧸ H)) = 0 :=
        congrArg (fun f : sumZeroSubmodule (Fin (Nat.card (G ⧸ H))) ↦ f.1 _) h
      have h3 : f (e.symm ((g : G) : G ⧸ H)) = -1 := by
        change (if _ then (Nat.card (G ⧸ H) : ℂ) else 0) - 1 = -1
        rw [ite_eq_right h1, zero_sub]
      rw [h3] at h2
      exact neg_ne_zero.2 one_ne_zero h2
    · intro g hg
      refine Subtype.ext (funext fun i ↦ ?_)
      have h1 : g⁻¹ • i = i₀ ↔ i = i₀ := by
        rw [inv_smul_eq_iff]
        have h2 : g • i₀ = i₀ := e.injective (by
          rw [he, e.apply_symm_apply]
          change ((g * 1 : G) : G ⧸ H) = _
          rw [mul_one]
          exact QuotientGroup.eq.2 (by simpa using hg))
        rw [h2]
      change (if g⁻¹ • i = i₀ then (Nat.card (G ⧸ H) : ℂ) else 0) - 1 =
        (if i = i₀ then (Nat.card (G ⧸ H) : ℂ) else 0) - 1
      rw [if_congr h1 rfl rfl]

/-- **`X^S = X^G` for the class of the representations without trivial summand** (T. tom Dieck,
*Transformation Groups*, p. 194). -/
theorem localizedSet_withoutTrivialSummand [Finite G] :
    localizedSet (withoutTrivialSummand G) X = MulAction.fixedPoints G X := by
  ext x
  rw [localizedSet, mem_ofPred_eq, mem_movableSubgroups_withoutTrivialSummand, not_not,
    Subgroup.eq_top_iff', MulAction.mem_fixedPoints]
  rfl

/-! ### The subcomplex -/

/-- For a pointed `G`-complex the union of `X^S` and the base point is a subcomplex. -/
theorem isSubcomplex_localizedSet [TopologicalSpace G] [TopologicalSpace X] {x₀ : X}
    (K : RelGCWComplex G (univ : Set X) {x₀}) :
    K.IsSubcomplex (localizedSet S X ∪ {x₀}) {x₀} := by
  have hanti : ∀ H ∈ movableSubgroups S, ∀ H' ≤ H, H' ∈ movableSubgroups S := by
    rintro H ⟨V, hV, v, hv0, hv⟩ H' h
    exact ⟨V, hV, v, hv0, fun g hg ↦ hv g (h hg)⟩
  have hconj : ∀ H ∈ movableSubgroups S, ∀ g : G,
      H.map (MulAut.conj g).toMonoidHom ∈ movableSubgroups S := by
    rintro H ⟨V, hV, v, hv0, hv⟩ g
    refine ⟨V, hV, g • v, (smul_eq_zero_iff_eq _).not.2 hv0, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    change (g * h * g⁻¹) • g • v = g • v
    rw [smul_smul, inv_mul_cancel_right, mul_smul, hv h hh]
  have h := K.isSubcomplex_isotropyIn (𝔉 := (movableSubgroups S)ᶜ) (fun H hH g h ↦ hH
      (hanti _ (hconj _ h g⁻¹) _ fun k hk ↦ ⟨g * k * g⁻¹, ⟨k, hk, rfl⟩, by simp [mul_assoc]⟩))
    (fun H hH H' h h' ↦ hH (hanti _ h' _ h)) (by
      rcases Set.subset_singleton_iff_eq.1 (inter_subset_left : {x₀} ∩ RelGCWComplex.isotropyIn
        (movableSubgroups S)ᶜ ⊆ {x₀}) with h | h <;> rw [h]
      exacts [isClosed_empty, K.isClosed_base])
  refine ⟨subset_univ _, inter_eq_right.2 subset_union_right, K.isClosed_base, ?_, ?_⟩
  · rintro g x (hx | rfl)
    · exact .inl (smul_mem_localizedSet g hx)
    · exact .inr (K.smul_mem_base g rfl)
  · rintro n j ⟨x, hxj, hx | hx⟩
    · exact (h.closedCell_subset n j ⟨x, hxj, trivial, hx⟩).trans
        (inter_subset_right.trans subset_union_left)
    · exact (disjoint_left.1 (K.disjoint_openCell_base n j) hxj hx).elim

/-! ### Maps with zero set `A` -/

/-- **Equivariant maps with prescribed zero set.** Let `(X, A)` be a relative `G`-complex of finite
dimension for the finite group `G`, such that the isotropy group of each point `x ∉ A` fixes a
non-zero vector in a representation of the class `S`. Then there are `V ∈ S` and a `G`-map `X → V`
with zero set `A`. -/
theorem RelGCWComplex.exists_equivariantMap_zeroSet [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] [TopologicalSpace X] [ContinuousSMul G X] {A : Set X}
    (K : RelGCWComplex G (univ : Set X) A) {d : ℕ} (hd : K.skeletonLT d = univ)
    (hA : ∀ x ∉ A, MulAction.stabilizer G x ∈ movableSubgroups S) :
    ∃ V : ComplexRep G, ComplexRepClass.mk V ∈ S ∧
      ∃ u : EquivariantMap G X V, ∀ x, u x = 0 ↔ x ∈ A := by
  obtain ⟨V, hV, h⟩ := exists_common_rep S
  obtain ⟨u, hu, huG, hu0⟩ := K.exists_map_copies_zeroSet V (fun n j ↦ by
    rw [← K.stabilizer_charMap_center n j]
    exact h _ (hA _ fun h' ↦ (K.charMap_center_mem n j).2 (K.base_subset_skeletonLT n h'))) d
  rw [hd] at hu huG hu0
  refine ⟨V.copies d, ?_, ⟨⟨u, continuousOn_univ.1 hu⟩, fun g x ↦ huG g x trivial⟩,
    fun x ↦ hu0 x trivial⟩
  rw [ComplexRep.mk_copies]
  exact S.nsmul_mem hV d

end LocalizedSet

end TopComb
