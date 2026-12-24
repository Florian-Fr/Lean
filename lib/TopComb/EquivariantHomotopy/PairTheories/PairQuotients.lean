module

public import TopComb.EquivariantHomotopy.PairTheories.UnstableExact
public import TopComb.EquivariantHomotopy.FamilyHomology.Pairs

/-!
# The mapping cone and the quotient of a pair of `G`-spaces

For a pair `(X, A)` of `G`-spaces let `C(A⁺ → X⁺)` be the mapping cone of the inclusion of the
spaces with an added base point (`TopComb.GTopPair.coneSpace`), and `X/A` the quotient, with
`X/∅ = X⁺` (`TopComb.GTopPair.quotSpace`). Both are functors of the pair. If `A ⊆ X` is a closed
`G`-cofibration, for instance if `(X, A)` is a `G`-complex and a subcomplex, then the map
`C(A⁺ → X⁺) → X/A` which collapses the cone is a pointed `G`-homotopy equivalence
(`TopComb.GTopPair.exists_coneToQuot_inverse`).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory unitInterval

universe u v

namespace TopComb

namespace PointedGSpace

variable {G : Type v} [Group G] {X Y Z : Type u} [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace Y] [MulAction G Y] [TopologicalSpace Z] [MulAction G Z]

/-- The pointed `G`-map `X⁺ → Y⁺` of a `G`-map `X → Y`. -/
def plusHom (f : EquivariantMap G X Y) :
    (addBasepoint X : PointedGSpace.{u} G) ⟶ addBasepoint Y :=
  ⟨⟨⟨Sum.map f id, f.continuous.sumMap continuous_id⟩, fun g x ↦ by
    rcases x with x | x
    exacts [congrArg Sum.inl (f.map_smul g x), rfl]⟩, rfl⟩

theorem plusHom_inl (f : EquivariantMap G X Y) (x : X) :
    (map (plusHom f)).1 (Sum.inl x) = Sum.inl (f x) := rfl

theorem plusHom_id : plusHom (.id G X) = 𝟙 (addBasepoint X) :=
  hom_ext_apply fun x ↦ by rcases x with x | x <;> rfl

theorem plusHom_comp (f : EquivariantMap G X Y) (g : EquivariantMap G Y Z) :
    plusHom (g.comp f) = plusHom f ≫ plusHom g :=
  hom_ext_apply fun x ↦ by rcases x with x | x <;> rfl

/-- A function on `W × X⁺` is continuous if its restrictions to `W × X` and `W × {+}` are so. -/
theorem continuous_prod_plus {W B : Type*} [TopologicalSpace W] [TopologicalSpace B]
    {F : W × AddBasepoint X → B} (h : Continuous fun p : W × X ↦ F (p.1, Sum.inl p.2))
    (h' : Continuous fun w : W ↦ F (w, Sum.inr ())) : Continuous F := by
  have h1 : Continuous fun p : W × Unit ↦ F (p.1, Sum.inr p.2) := h'.comp continuous_fst
  refine ((h.sumElim h1).comp
    (Homeomorph.prodSumDistrib (X := W) (Y := X) (Z := Unit)).continuous).congr ?_
  rintro ⟨w, x | x⟩ <;> rfl

theorem plusHom_homotopic {f₀ f₁ : EquivariantMap G X Y} (K : EquivariantHomotopy f₀ f₁) :
    Homotopic (plusHom f₀) (plusHom f₁) :=
  homotopic_mk (fun p ↦ p.2.elim (fun x ↦ Sum.inl (K (p.1, x))) fun _ ↦ Sum.inr ())
    (continuous_prod_plus (continuous_inl.comp K.continuous) continuous_const)
    (fun x ↦ by rcases x with x | x; exacts [congrArg Sum.inl (K.apply_zero x), rfl])
    (fun x ↦ by rcases x with x | x; exacts [congrArg Sum.inl (K.apply_one x), rfl])
    (fun t g x ↦ by rcases x with x | x; exacts [congrArg Sum.inl (K.map_smul t g x), rfl])
    fun _ ↦ rfl

end PointedGSpace

namespace GTopPair

open PointedGSpace

variable {G : Type u} [Group G] [TopologicalSpace G] (P : GTopPair G) {Q R : GTopPair G}

/-- The inclusion `A⁺ → X⁺` of a pair. -/
def plusIncl : (addBasepoint P.sub : PointedGSpace.{u} G) ⟶ addBasepoint P.carrier :=
  plusHom (inclMap P.sub)

/-- **The mapping cone** `C(A⁺ → X⁺)` of a pair `(X, A)`. -/
def coneSpace : PointedGSpace.{u} G := cone P.plusIncl

/-- **The quotient** `X/A` of a pair `(X, A)`; for `A = ∅` it is `X⁺`. -/
def quotSpace : PointedGSpace.{u} G := ⟨Collapse P.sub, Collapse.pt _, Collapse.smul_pt⟩

variable {P}

theorem plusIncl_naturality (f : P ⟶ Q) :
    plusHom (subMap f) ≫ Q.plusIncl = P.plusIncl ≫ plusHom f.toMap :=
  hom_ext_apply fun x ↦ by rcases x with x | x <;> rfl

/-- The map of mapping cones of a map of pairs. -/
def coneSpaceMap (f : P ⟶ Q) : P.coneSpace ⟶ Q.coneSpace :=
  coneMap P.plusIncl Q.plusIncl (plusHom (subMap f)) (plusHom f.toMap) (plusIncl_naturality f)

/-- The map of quotients of a map of pairs. -/
def quotSpaceMap (f : P ⟶ Q) : P.quotSpace ⟶ Q.quotSpace :=
  ⟨Collapse.descendEquivariant (E := P.sub) (y₀ := Collapse.pt Q.sub) (Collapse.mkMap.comp f.toMap)
    Collapse.smul_pt fun x hx ↦ Collapse.mk_of_mem (f.mapsTo x hx), rfl⟩

theorem coneSpaceMap_id : coneSpaceMap (𝟙 P) = 𝟙 P.coneSpace :=
  cone_hom_ext _ (fun x _ ↦ by rcases x with x | x <;> rfl)
    fun y ↦ by rcases y with y | y <;> rfl

theorem coneSpaceMap_comp (f : P ⟶ Q) (g : Q ⟶ R) :
    coneSpaceMap (f ≫ g) = coneSpaceMap f ≫ coneSpaceMap g :=
  cone_hom_ext _ (fun x _ ↦ by rcases x with x | x <;> rfl)
    fun y ↦ by rcases y with y | y <;> rfl

theorem quotSpaceMap_id : quotSpaceMap (𝟙 P) = 𝟙 P.quotSpace :=
  hom_ext_apply fun z ↦ Collapse.induction (p := fun z ↦ (map (quotSpaceMap (𝟙 P))).1 z = z)
    (fun _ ↦ rfl) rfl z

theorem quotSpaceMap_comp (f : P ⟶ Q) (g : Q ⟶ R) :
    quotSpaceMap (f ≫ g) = quotSpaceMap f ≫ quotSpaceMap g :=
  hom_ext_apply fun z ↦ Collapse.induction (p := fun z ↦ (map (quotSpaceMap (f ≫ g))).1 z =
    (map (quotSpaceMap f ≫ quotSpaceMap g)).1 z) (fun _ ↦ rfl) rfl z

/-- Homotopic maps of pairs induce homotopic maps of mapping cones. -/
theorem coneSpaceMap_homotopic {f₀ f₁ : P ⟶ Q} (h : GHomotopic f₀ f₁) :
    Homotopic (coneSpaceMap f₀) (coneSpaceMap f₁) := by
  obtain ⟨F, h0, h1, hG, hs⟩ := h
  let Fs : I → AddBasepoint P.sub → AddBasepoint Q.sub := fun s x ↦
    x.elim (fun a : P.sub ↦ Sum.inl ⟨F (s, a.1), hs s a.1 a.2⟩) fun _ ↦ Sum.inr ()
  have hFs : Continuous fun p : I × AddBasepoint P.sub ↦ Fs p.1 p.2 :=
    continuous_prod_plus (continuous_inl.comp ((F.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _)) continuous_const
  refine cone_homotopic_of P.plusIncl (fun s x t ↦ conePoint Q.plusIncl (Fs s x) t)
    (fun s y ↦ (map (coneIncl Q.plusIncl)).1 (y.elim (fun x ↦ Sum.inl (F (s, x)))
      fun _ ↦ Sum.inr ())) ?_ ?_ ?_ ?_ (fun _ ↦ rfl) (fun _ _ ↦ conePoint_zero _ _)
        (fun _ _ ↦ conePoint_pt _ _) ?_ ?_ ?_ ?_ ?_
  · exact (continuous_conePoint Q.plusIncl).comp
      ((hFs.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))
  · refine (map (coneIncl Q.plusIncl)).1.continuous.comp ?_
    exact continuous_prod_plus (continuous_inl.comp F.continuous) continuous_const
  · rintro g s (x | x) t
    · exact congrArg (fun a ↦ conePoint Q.plusIncl (Sum.inl a) t) (Subtype.ext (hG s g x))
    · rfl
  · rintro g s (x | x)
    · exact congrArg (fun a ↦ (map (coneIncl Q.plusIncl)).1 (Sum.inl a)) (hG s g x)
    · rfl
  · rintro s (x | x) <;> exact conePoint_one _ _
  · rintro (x | x) t
    · exact congrArg (fun a ↦ conePoint Q.plusIncl (Sum.inl a) t) (Subtype.ext (h0 x))
    · rfl
  · rintro (x | x) t
    · exact congrArg (fun a ↦ conePoint Q.plusIncl (Sum.inl a) t) (Subtype.ext (h1 x))
    · rfl
  · rintro (x | x)
    · exact congrArg (fun a ↦ (map (coneIncl Q.plusIncl)).1 (Sum.inl a)) (h0 x)
    · rfl
  · rintro (x | x)
    · exact congrArg (fun a ↦ (map (coneIncl Q.plusIncl)).1 (Sum.inl a)) (h1 x)
    · rfl

/-! ### The comparison -/

variable (P)

/-- **The map** `C(A⁺ → X⁺) → X/A` which collapses the cone. -/
def coneToQuot : P.coneSpace ⟶ P.quotSpace :=
  MappingCone.desc (addBasepoint P.sub : PointedGSpace.{u} G).smul_pt (map P.plusIncl)
    (fun _ _ ↦ Collapse.pt P.sub) (fun y ↦ y.elim (Collapse.mk P.sub) fun _ ↦ Collapse.pt P.sub)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun x ↦ by rcases x with x | x; exacts [(Collapse.mk_of_mem x.2).symm, rfl]) continuous_const
    (Collapse.continuous_mk.sumElim continuous_const) (fun _ _ _ ↦ (Collapse.smul_pt _).symm)
    (fun g y ↦ by rcases y with y | y; exacts [rfl, (Collapse.smul_pt g).symm]) rfl

theorem coneToQuot_conePoint (a) (t : I) :
    (map P.coneToQuot).1 (conePoint P.plusIncl a t) = Collapse.pt P.sub := rfl

theorem coneToQuot_inl (x : P.carrier) :
    (map P.coneToQuot).1 ((map (coneIncl P.plusIncl)).1 (Sum.inl x)) = Collapse.mk P.sub x := rfl

variable {P} in
theorem coneToQuot_naturality (f : P ⟶ Q) :
    coneSpaceMap f ≫ Q.coneToQuot = P.coneToQuot ≫ quotSpaceMap f :=
  cone_hom_ext _ (fun x _ ↦ by rcases x with x | x <;> rfl)
    fun y ↦ by rcases y with y | y <;> rfl

/-- **The mapping cone and the quotient of a cofibration**: for a closed `G`-cofibration `A ⊆ X`
the map `C(A⁺ → X⁺) → X/A` is a pointed `G`-homotopy equivalence. -/
theorem exists_coneToQuot_inverse (h : IsGCofibration G (P.sub : Set P.carrier)) :
    ∃ r : P.quotSpace ⟶ P.coneSpace, Homotopic (P.coneToQuot ≫ r) (𝟙 _) ∧
      Homotopic (r ≫ P.coneToQuot) (𝟙 _) := by
  classical
  obtain ⟨H, w, hHG, hwG, hH0, hHA, hwA, hw⟩ := h.exists_relativeDeformation P.sub
  let i := P.plusIncl
  let ι : P.carrier → P.coneSpace := fun x ↦ (map (coneIncl i)).1 (Sum.inl x)
  have hι : Continuous ι := (map (coneIncl i)).1.continuous.comp continuous_inl
  let F : I → P.carrier → P.coneSpace := fun s x ↦
    if hx : H (1, x) ∈ P.sub then conePoint i (Sum.inl ⟨H (1, x), hx⟩) (σ (s * σ (w x)))
    else ι (H (1, x))
  have hF1 : ∀ s x (hx : H (1, x) ∈ P.sub), F s x =
      conePoint i (Sum.inl ⟨H (1, x), hx⟩) (σ (s * σ (w x))) := fun s x hx ↦ dite_eq_left hx
  have hF2 : ∀ s x, s = 0 ∨ w x = 1 → F s x = ι (H (1, x)) := fun s x hx ↦ by
    by_cases hx' : H (1, x) ∈ P.sub
    · have h1 : σ (s * σ (w x)) = 1 := by
        rcases hx with rfl | hx
        · rw [zero_mul, symm_zero]
        · rw [hx, symm_one, mul_zero, symm_zero]
      rw [hF1 s x hx', h1]
      exact conePoint_one i _
    · exact dite_eq_right hx'
  have hFA : ∀ s x (hx : x ∈ P.sub), F s x = conePoint i (Sum.inl ⟨x, hx⟩) (σ s) := by
    intro s x hx
    have h1 : H (1, x) ∈ P.sub := by rwa [hHA 1 x hx]
    rw [hF1 s x h1, hwA x hx, symm_zero, mul_one]
    exact congrArg (fun a ↦ conePoint i (Sum.inl a) (σ s)) (Subtype.ext (hHA 1 x hx))
  have hH1 : Continuous fun p : I × P.carrier ↦ H (1, p.2) :=
    H.continuous.comp (continuous_const.prodMk continuous_snd)
  have hFc : Continuous fun p : I × P.carrier ↦ F p.1 p.2 := by
    have hc1 : IsClosed {p : I × P.carrier | H (1, p.2) ∈ P.sub} := h.1.preimage hH1
    have hc2 : IsClosed {p : I × P.carrier | w p.2 = 1} :=
      isClosed_singleton.preimage (w.continuous.comp continuous_snd)
    rw [← continuousOn_univ, show (univ : Set (I × P.carrier)) =
      {p | H (1, p.2) ∈ P.sub} ∪ {p | w p.2 = 1} from
        (eq_univ_of_forall fun p ↦ or_iff_not_imp_right.2 (hw p.2)).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hc1 hc2
    · rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous fun p : {p : I × P.carrier | H (1, p.2) ∈ P.sub} ↦
          conePoint i (Sum.inl ⟨H (1, p.1.2), p.2⟩) (σ (p.1.1 * σ (w p.1.2))) :=
        (continuous_conePoint i).comp ((continuous_inl.comp
          ((hH1.comp continuous_subtype_val).subtype_mk _)).prodMk (by fun_prop))
      exact h1.congr fun p ↦ (hF1 p.1.1 p.1.2 p.2).symm
    · exact (hι.comp hH1).continuousOn.congr fun p hp ↦ hF2 p.1 p.2 (.inr hp)
  have hFG : ∀ (g : G) s x, F s (g • x) = g • F s x := by
    intro g s x
    by_cases hx : H (1, x) ∈ P.sub
    · have hx' : H (1, g • x) ∈ P.sub := by
        rw [hHG]
        exact P.sub.smul_mem g hx
      rw [hF1 _ _ hx', hF1 _ _ hx, hwG]
      exact congrArg (fun a ↦ conePoint i (Sum.inl a) (σ (s * σ (w x)))) (Subtype.ext (hHG g 1 x))
    · have h1 : w x = 1 := by
        by_contra h1
        exact hx (hw x h1)
      rw [hF2 s x (.inr h1), hF2 s (g • x) (.inr ((hwG g x).trans h1)), hHG]
      rfl
  let r : P.quotSpace ⟶ P.coneSpace :=
    ⟨Collapse.descendEquivariant (E := P.sub) (y₀ := P.coneSpace.pt)
      ⟨⟨F 1, hFc.comp (continuous_const.prodMk continuous_id)⟩, fun g x ↦ hFG g 1 x⟩
      P.coneSpace.smul_pt fun x hx ↦ (hFA 1 x hx).trans (by
        rw [symm_one]; exact conePoint_zero i _), rfl⟩
  -- the end of the deformation, as a map of the mapping cone
  let β : EquivariantMap G P.carrier P.carrier :=
    ⟨⟨fun x ↦ H (1, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun g x ↦ hHG g 1 x⟩
  let K : P.coneSpace ⟶ P.coneSpace := coneMap i i (𝟙 _) (plusHom β) (hom_ext_apply fun x ↦ by
    rcases x with x | x
    exacts [congrArg Sum.inl (hHA 1 x.1 x.2).symm, rfl])
  refine ⟨r, Homotopic.trans (g := K) (Homotopic.symm ?_) (Homotopic.symm ?_), ?_⟩
  · refine cone_homotopic_of i (fun s a t ↦ conePoint i a (t * σ s))
      (fun s y ↦ y.elim (F s) fun _ ↦ P.coneSpace.pt) ?_ ?_ (fun g s a t ↦ rfl) ?_ (fun _ ↦ rfl)
        (fun s a ↦ by rw [zero_mul]; exact conePoint_zero i a) (fun s t ↦ conePoint_pt i _) ?_ ?_ ?_
          ?_ ?_
    · have h1 : Continuous fun p : I × (AddBasepoint P.sub × I) ↦ p.2.2 * σ p.1 :=
        (continuous_snd.comp continuous_snd).mul (continuous_symm.comp continuous_fst)
      exact (continuous_conePoint i).comp ((continuous_fst.comp continuous_snd).prodMk h1)
    · exact continuous_prod_plus hFc continuous_const
    · rintro g s (x | x)
      exacts [hFG g s x, (P.coneSpace.smul_pt g).symm]
    · rintro s (x | x)
      · rw [one_mul]
        exact (hFA s x.1 x.2).symm
      · exact conePoint_pt i _
    · intro a t
      rw [symm_zero, mul_one]
      rfl
    · intro a t
      rw [symm_one, mul_zero]
      exact conePoint_zero i a
    · rintro (x | x)
      exacts [hF2 0 x (.inl rfl), rfl]
    · rintro (x | x) <;> rfl
  · refine cone_homotopic_of i (fun _ a t ↦ conePoint i a t)
      (fun s y ↦ (map (coneIncl i)).1 (y.elim (fun x ↦ Sum.inl (H (s, x))) fun _ ↦ Sum.inr ())) ?_
        ?_ (fun g s a t ↦ rfl) ?_ (fun _ ↦ rfl) (fun s a ↦ conePoint_zero i a)
          (fun s t ↦ conePoint_pt i t) ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_ ?_
    · exact (continuous_conePoint i).comp continuous_snd
    · exact (map (coneIncl i)).1.continuous.comp
        (continuous_prod_plus (continuous_inl.comp H.continuous) continuous_const)
    · rintro g s (x | x)
      exacts [congrArg ι (hHG g s x), rfl]
    · rintro s (x | x)
      · refine (conePoint_one i _).trans ?_
        exact congrArg ι (hHA s x.1 x.2).symm
      · exact conePoint_one i _
    · rintro (x | x)
      exacts [congrArg ι (hH0 x), rfl]
    · rintro (x | x) <;> rfl
  · refine Homotopic.symm (homotopic_mk (fun p : I × Collapse P.sub ↦
      AdjunctionSpace.desc (X := P.carrier) ((Collapse.mkMap (E := P.sub)).toContinuousMap.comp
        (H.curry p.1)) (ContinuousMap.const _ (Collapse.pt P.sub)) (fun a ↦
          Collapse.mk_of_mem (by
            change H (p.1, a.1) ∈ P.sub
            rw [hHA p.1 a.1 a.2]
            exact a.2)) p.2) ?_ ?_ ?_ ?_ fun _ ↦ rfl)
    · exact AdjunctionSpace.continuous_prod_iff.2
        ⟨Collapse.continuous_mk.comp H.continuous, continuous_const⟩
    · intro z
      induction z using Collapse.induction with
      | hmk x => exact congrArg (Collapse.mk P.sub) (hH0 x)
      | hpt => rfl
    · intro z
      induction z using Collapse.induction with
      | hmk x =>
        change Collapse.mk P.sub (H (1, x)) = (map P.coneToQuot).1 (F 1 x)
        by_cases hx : H (1, x) ∈ P.sub
        · rw [hF1 1 x hx]
          exact Collapse.mk_of_mem hx
        · have h1 : w x = 1 := by
            by_contra h1
            exact hx (hw x h1)
          rw [hF2 1 x (.inr h1)]
          rfl
      | hpt => rfl
    · intro t g z
      induction z using Collapse.induction with
      | hmk x => exact congrArg (Collapse.mk P.sub) (hHG g t x)
      | hpt => exact (Collapse.smul_pt g).symm

end GTopPair

end TopComb
