module

public import TopComb.GCW.Whitehead

/-!
# The cylinder on a relative `G`-CW complex

For a relative `G`-complex `(C, D)` in `X`, the cylinder `(C × I, C × ∂I ∪ D × I)` is a relative
`G`-complex (T. tom Dieck, *Transformation Groups*, used in the proof of II(2.6)): its
`(n + 1)`-cells are the products `G/H_j × Dⁿ × I` of the `n`-cells of `(C, D)` with `I`, with the
cube `Dⁿ × I = D^{n+1}` (`TopComb.cubeSuccHomeomorph`). The ambient space is `TopComb.GCyl X`,
the product `I × X` with `G` acting on `X` (`TopComb.RelGCWComplex.cylinder`).

If `Dim(C, D) < ν`, then `Dim` of the cylinder is `≤ ν` (`RelGCWComplex.DimLT.cylinder_dimLE`).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

universe u v

/-- The cylinder `I × X`, on which a group acting on `X` acts through the second factor. -/
def GCyl (X : Type u) : Type u := I × X

namespace GCyl

variable {G : Type v} [Group G] {X : Type u}

/-- The identification of `GCyl X` with `I × X`. -/
def equivProd : GCyl X ≃ I × X := Equiv.refl _

instance [TopologicalSpace X] : TopologicalSpace (GCyl X) := instTopologicalSpaceProd

instance [MulAction G X] : MulAction G (GCyl X) where
  smul g p := ((equivProd p).1, g • (equivProd p).2)
  one_smul p := Prod.ext rfl (one_smul G (equivProd p).2)
  mul_smul g g' p := Prod.ext rfl (mul_smul g g' (equivProd p).2)

theorem smul_def [MulAction G X] (g : G) (p : GCyl X) :
    equivProd (g • p) = ((equivProd p).1, g • (equivProd p).2) := rfl

/-- `GCyl X` is homeomorphic to `I × X`. -/
def homeomorphProd [TopologicalSpace X] : GCyl X ≃ₜ I × X := Homeomorph.refl (I × X)

instance [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    ContinuousSMul G (GCyl X) :=
  ⟨continuous_snd.fst.prodMk (continuous_fst.smul continuous_snd.snd)⟩

/-- A set of `GCyl X` as a set of `I × X`. -/
def toProdSet (s : Set (GCyl X)) : Set (I × X) := s

theorem mem_toProdSet {s : Set (GCyl X)} {p : I × X} : p ∈ toProdSet s ↔ (p : GCyl X) ∈ s :=
  Iff.rfl

theorem isClosed_toProdSet [TopologicalSpace X] {s : Set (GCyl X)} :
    IsClosed (toProdSet s) ↔ IsClosed s :=
  Iff.rfl

theorem stabilizer_eq [MulAction G X] (p : GCyl X) :
    MulAction.stabilizer G p = MulAction.stabilizer G (equivProd p).2 := by
  ext g
  simp only [MulAction.mem_stabilizer_iff]
  constructor
  · intro h
    exact congrArg Prod.snd (congrArg equivProd h)
  · intro h
    exact Prod.ext rfl h

end GCyl

namespace RelGCWComplex

variable {G : Type v} [Group G] [TopologicalSpace G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] {C D : Set X} (K : RelGCWComplex G C D)

/-- The base `C × ∂I ∪ D × I` of the cylinder. -/
def cylBase : Set (GCyl X) := {p | ((p.1 = 0 ∨ p.1 = 1) ∧ p.2 ∈ C) ∨ p.2 ∈ D}

/-- The skeleta of the cylinder: `C × ∂I ∪ D × I ∪ X_{m-1} × I`. -/
def cylSkeletonLT : ℕ → Set (GCyl X)
  | 0 => cylBase (C := C) (D := D)
  | m + 1 => cylBase (C := C) (D := D) ∪ {p | p.2 ∈ K.skeletonLT m}

include K in
theorem smul_mem_cylBase (g : G) {p : GCyl X} (hp : p ∈ cylBase (C := C) (D := D)) :
    g • p ∈ cylBase (C := C) (D := D) := by
  rcases hp with ⟨h1, h2⟩ | h
  · exact .inl ⟨h1, K.smul_mem g h2⟩
  · exact .inr (K.smul_mem_base g h)

theorem smul_mem_cylSkeletonLT (g : G) {m : ℕ} {p : GCyl X} (hp : p ∈ K.cylSkeletonLT m) :
    g • p ∈ K.cylSkeletonLT m := by
  cases m with
  | zero => exact K.smul_mem_cylBase g hp
  | succ m =>
    rcases hp with h | h
    · exact .inl (K.smul_mem_cylBase g h)
    · exact .inr (K.smul_mem_skeletonLT g h)

theorem cylSkeletonLT_one : K.cylSkeletonLT 1 = cylBase (C := C) (D := D) := by
  refine union_eq_left.2 fun p hp ↦ .inr ?_
  simpa [K.skeletonLT_zero] using hp

variable [ContinuousSMul G X]

/-- The `(m + 1)`-cells of the cylinder: the products of the `m`-cells with `I`. -/
def cylCells (m : ℕ) :
    GCellAttachment.{u, v, u} G (K.cylSkeletonLT (m + 1)) (K.cylSkeletonLT (m + 2)) (m + 1) where
  ι := K.cell m
  isotropy := K.isotropy m
  isClosed_isotropy := (K.cells m).isClosed_isotropy
  charMap j := ⟨fun y ↦ (((cubeSuccHomeomorph m y).1, K.charMap m j (cubeSuccHomeomorph m y).2) :
      I × X), by fun_prop⟩
  smul_charMap j h hh y := Prod.ext rfl ((K.cells m).smul_charMap j h hh _)
  subset := union_subset_union_right _ fun p hp ↦ K.skeletonLT_subset_succ m hp
  smul_mem_base g p hp := K.smul_mem_cylSkeletonLT g hp
  smul_charMap_mem j g y := .inr ((K.cells m).smul_charMap_mem j g _)
  charMap_mem_base j y hy := by
    rcases (cubeSuccHomeomorph_mem_iff y).2 hy with h | h | h
    · exact .inl (.inl ⟨.inl h, K.skeletonLT_subset _ ((K.cells m).charMap_mem j _)⟩)
    · exact .inl (.inl ⟨.inr h, K.skeletonLT_subset _ ((K.cells m).charMap_mem j _)⟩)
    · exact .inr ((K.cells m).charMap_mem_base j _ h)
  charMap_notMem_base j y hy := by
    have hb : cubeSuccHomeomorph m y ∉ cubeSuccBoundary m := fun h ↦
      hy.ne ((cubeSuccHomeomorph_mem_iff y).1 h)
    simp only [cubeSuccBoundary, mem_ofPred_eq, not_or] at hb
    obtain ⟨h0, h1, h2⟩ := hb
    have h2' : ‖(((cubeSuccHomeomorph m y).2 : CubeDisk m) : Fin m → ℝ)‖ < 1 :=
      (CubeDisk.norm_lt_one_or_eq_one _).resolve_right h2
    have hnot := (K.cells m).charMap_notMem_base j _ h2'
    rintro ((⟨h01 | h01, -⟩ | hD) | hA)
    · exact h0 h01
    · exact h1 h01
    · exact hnot (K.base_subset_skeletonLT m hD)
    · exact hnot hA
  injective {j j' g g' y y'} hy hy' h := by
    have hint : ∀ y : CubeDisk (m + 1), ‖(y : Fin (m + 1) → ℝ)‖ < 1 →
        ‖(((cubeSuccHomeomorph m y).2 : CubeDisk m) : Fin m → ℝ)‖ < 1 := by
      intro y hy
      refine (CubeDisk.norm_lt_one_or_eq_one _).resolve_right fun h2 ↦ hy.ne ?_
      exact (cubeSuccHomeomorph_mem_iff y).1 (.inr (.inr h2))
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change (cubeSuccHomeomorph m y).1 = (cubeSuccHomeomorph m y').1 at h1
    change g • K.charMap m j _ = g' • K.charMap m j' _ at h2
    obtain ⟨rfl, hx, hk⟩ := (K.cells m).injective (hint y hy) (hint y' hy') h2
    refine ⟨rfl, (cubeSuccHomeomorph m).injective (Prod.ext h1 hx), hk⟩
  exists_eq p hp hpA := by
    obtain ⟨t, x⟩ := p
    have hpB : x ∈ K.skeletonLT (m + 1) := by
      rcases hp with h | h
      · exact absurd (.inl h) hpA
      · exact h
    have hxA : x ∉ K.skeletonLT m := fun h ↦ hpA (.inr h)
    obtain ⟨j, g, x', hx', rfl⟩ := (K.cells m).exists_eq x hpB hxA
    have ht0 : t ≠ 0 := fun h ↦ hpA (.inl (.inl ⟨.inl h, K.smul_mem g
      (K.skeletonLT_subset _ ((K.cells m).charMap_mem j x'))⟩))
    have ht1 : t ≠ 1 := fun h ↦ hpA (.inl (.inl ⟨.inr h, K.smul_mem g
      (K.skeletonLT_subset _ ((K.cells m).charMap_mem j x'))⟩))
    refine ⟨j, g, (cubeSuccHomeomorph m).symm (t, x'), ?_, ?_⟩
    · refine (CubeDisk.norm_lt_one_or_eq_one _).resolve_right fun h ↦ ?_
      rcases (cubeSuccHomeomorph_mem_iff _).2 h with h | h | h <;>
        rw [Homeomorph.apply_symm_apply] at h
      · exact ht0 h
      · exact ht1 h
      · exact hx'.ne h
    · change ((cubeSuccHomeomorph m ((cubeSuccHomeomorph m).symm (t, x'))).1,
        g • K.charMap m j (cubeSuccHomeomorph m ((cubeSuccHomeomorph m).symm (t, x'))).2) = (t, _)
      rw [Homeomorph.apply_symm_apply]
  isClosed_of S hS hSA hS' := by
    have hP : IsClosed (S ∩ {p : GCyl X | p.2 ∈ K.skeletonLT (m + 1)}) := by
      rw [← GCyl.isClosed_toProdSet]
      refine (K.cells m).isClosed_prod_of (K.isClosed_skeletonLT m) (W := I)
        (fun p hp ↦ ⟨mem_univ _, hp.2⟩) ?_ fun j ↦ ?_
      · have hset : GCyl.toProdSet (S ∩ {p : GCyl X | p.2 ∈ K.skeletonLT (m + 1)}) ∩
            (univ : Set I) ×ˢ K.skeletonLT m =
            GCyl.toProdSet ((S ∩ K.cylSkeletonLT (m + 1)) ∩
              {p : GCyl X | p.2 ∈ K.skeletonLT m}) := by
          ext p
          rw [mem_inter_iff, GCyl.mem_toProdSet, GCyl.mem_toProdSet, mem_prod]
          exact ⟨fun ⟨⟨h1, _⟩, _, h3⟩ ↦ ⟨⟨h1, .inr h3⟩, h3⟩,
            fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨⟨h1, K.skeletonLT_subset_succ m h3⟩, mem_univ _, h3⟩⟩
        rw [hset, GCyl.isClosed_toProdSet]
        exact hSA.inter ((K.isClosed_skeletonLT m).preimage
          (continuous_snd (X := I) (Y := X)))
      · have := (hS' j).preimage (f := fun q : I × (G × CubeDisk m) ↦
          (q.2.1, (cubeSuccHomeomorph m).symm (q.1, q.2.2))) (by fun_prop)
        convert this using 1
        ext ⟨t, g, x⟩
        rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq]
        change ((t, g • K.charMap m j x) ∈ S ∧ _) ↔ (((cubeSuccHomeomorph m
          ((cubeSuccHomeomorph m).symm (t, x))).1, g • K.charMap m j (cubeSuccHomeomorph m
            ((cubeSuccHomeomorph m).symm (t, x))).2) : I × X) ∈ S
        rw [Homeomorph.apply_symm_apply]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (K.cells m).smul_charMap_mem j g x⟩⟩
    have : S = (S ∩ K.cylSkeletonLT (m + 1)) ∪
        (S ∩ {p : GCyl X | p.2 ∈ K.skeletonLT (m + 1)}) := by
      refine Subset.antisymm (fun p hp ↦ ?_) (union_subset inter_subset_left inter_subset_left)
      rcases hS hp with h | h
      · exact .inl ⟨hp, .inl h⟩
      · exact .inr ⟨hp, h⟩
    rw [this]
    exact hSA.union hP

/-- **The cylinder** `(C × I, C × ∂I ∪ D × I)` on a relative `G`-complex `(C, D)`, in the ambient
space `GCyl X = I × X`, with skeleta `C × ∂I ∪ D × I ∪ X_{m-1} × I`. -/
def cylinder : RelGCWComplex G {p : GCyl X | p.2 ∈ C} (cylBase (C := C) (D := D)) where
  skeletonLT := K.cylSkeletonLT
  skeletonLT_zero := rfl
  isGCellAttachment m := by
    cases m with
    | zero =>
      rw [cylSkeletonLT_one]
      exact (GCellAttachment.empty.{u, v, u} G _ (fun g _ hp ↦ K.smul_mem_cylBase g hp) 0
        ).isGCellAttachment
    | succ m => exact (K.cylCells m).isGCellAttachment
  isClosed_base := by
    refine (((isClosed_singleton.preimage continuous_fst).union
      (isClosed_singleton.preimage continuous_fst)).inter
        (K.isClosed.preimage continuous_snd)).union
      (K.isClosed_base.preimage (continuous_snd (X := I) (Y := X)))
  iUnion_skeletonLT := by
    refine Subset.antisymm (iUnion_subset fun m p hp ↦ ?_) fun p hp ↦ ?_
    · have hbase : ∀ {p : GCyl X}, p ∈ cylBase (C := C) (D := D) → p.2 ∈ C := by
        rintro p (⟨-, h⟩ | h)
        exacts [h, K.base_subset h]
      cases m with
      | zero => exact hbase hp
      | succ m =>
        rcases hp with h | h
        exacts [hbase h, K.skeletonLT_subset m h]
    · obtain ⟨m, hm⟩ := mem_iUnion.1 (K.iUnion_skeletonLT.symm.subset (show p.2 ∈ C from hp))
      exact mem_iUnion.2 ⟨m + 1, .inr hm⟩
  isClosed_of_inter S hS h := by
    rw [← GCyl.isClosed_toProdSet]
    refine K.isClosed_prod_of_skeletonLT (W := I) (fun p hp ↦ ⟨mem_univ _, hS hp⟩)
      fun n ↦ ?_
    have hset : GCyl.toProdSet S ∩ (univ : Set I) ×ˢ K.skeletonLT n =
        GCyl.toProdSet ((S ∩ K.cylSkeletonLT (n + 1)) ∩
          {p : GCyl X | p.2 ∈ K.skeletonLT n}) := by
      ext p
      rw [mem_inter_iff, GCyl.mem_toProdSet, GCyl.mem_toProdSet, mem_prod]
      exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨⟨h1, .inr h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, mem_univ _, h2⟩⟩
    rw [hset, GCyl.isClosed_toProdSet]
    exact (h (n + 1)).inter ((K.isClosed_skeletonLT n).preimage
      (continuous_snd (X := I) (Y := X)))

theorem cylinder_skeletonLT (m : ℕ) :
    (cylinder K).skeletonLT m = cylSkeletonLT K m := rfl

variable {K} in
/-- If `Dim(C, D) < ν`, the cylinder has `Dim ≤ ν`. -/
theorem DimLT.cylinder_dimLE {ν : Subgroup G → ℕ∞} (h : K.DimLT ν) : K.cylinder.DimLE ν := by
  intro n p hp hp'
  rw [cylinder_skeletonLT] at hp hp'
  cases n with
  | zero =>
    rw [cylSkeletonLT_one] at hp
    exact absurd hp hp'
  | succ m =>
    have h2 : p.2 ∈ K.skeletonLT (m + 1) := by
      rcases hp with h | h
      · exact absurd (.inl h) hp'
      · exact h
    have h3 : p.2 ∉ K.skeletonLT m := fun h ↦ hp' (.inr h)
    rw [GCyl.stabilizer_eq]
    exact Order.add_one_le_of_lt (h m p.2 h2 h3)

end RelGCWComplex

end TopComb
