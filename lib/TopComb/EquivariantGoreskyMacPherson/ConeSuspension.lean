module

public import TopComb.EquivariantGoreskyMacPherson.LinkComparison
public import TopComb.EquivariantGoreskyMacPherson.LowestComponent

/-!
# The cohomology of the cone of a lattice and its proper part

Let `L` be a finite lattice with `⊥ ≠ ⊤`. The cohomology of the space `bottomCone L` relative to its
boundary is the reduced cohomology of the order complex of the open interval `(⊥, ⊤)`, with a shift
of the degree by two: `Ȟⁿ(bottomCone L, ∂; M) ≅ H̃ⁿ⁻²(Δ(⊥, ⊤); M)`, compatibly with the order
automorphisms of `L` (`TopComb.EquivariantGM.exists_coneReducedEquiv`).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology SSet
open scoped unitInterval

namespace TopComb.EquivariantGM

open Cech FlatSystem

variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L]

omit [Fintype L] in
theorem map_mem_proper (γ : L ≃o L) {a : L} (h : a ∈ Ioo (⊥ : L) ⊤) : γ a ∈ Ioo (⊥ : L) ⊤ :=
  ⟨γ.map_bot ▸ γ.lt_iff_lt.2 h.1, γ.map_top ▸ γ.lt_iff_lt.2 h.2⟩

/-- The order automorphism of the open interval `(⊥, ⊤)` that is induced by an automorphism of the
lattice. -/
def properMap (γ : L ≃o L) : Ioo (⊥ : L) ⊤ ≃o Ioo (⊥ : L) ⊤ where
  toFun a := ⟨γ a, map_mem_proper γ a.2⟩
  invFun a := ⟨γ.symm a, map_mem_proper γ.symm a.2⟩
  left_inv a := Subtype.ext (γ.symm_apply_apply a)
  right_inv a := Subtype.ext (γ.apply_symm_apply a)
  map_rel_iff' := γ.le_iff_le

/-! ### The extension by zero -/

omit [Fintype L] in
theorem extendZero_apply (s : Ioo (⊥ : L) ⊤ → ℝ) (a : Ioo (⊥ : L) ⊤) :
    extendTop ⊥ s 0 a = s a := extendTop_of_mem a.2

omit [Fintype L] in
theorem extendZero_of_notMem (s : Ioo (⊥ : L) ⊤ → ℝ) {a : L} (h : a ∉ Ioo (⊥ : L) ⊤) :
    extendTop ⊥ s 0 a = 0 := (dite_eq_right h).trans (ite_self _)

omit [Fintype L] in
theorem mem_of_extendZero_ne_zero {s : Ioo (⊥ : L) ⊤ → ℝ} {a : L}
    (h : extendTop ⊥ s 0 a ≠ 0) : a ∈ Ioo (⊥ : L) ⊤ :=
  by_contra fun h' => h (extendZero_of_notMem s h')

variable [Fintype (Ioo (⊥ : L) ⊤)]

theorem sum_extendZero (s : Ioo (⊥ : L) ⊤ → ℝ) : ∑ a, extendTop ⊥ s 0 a = ∑ a, s a :=
  (sum_extendTop s 0).trans (add_zero _)

/-- The cone over the order complex of `(⊥, ⊤)` in the cone of the lattice. -/
def properInclusion : C(coneBall (Ioo (⊥ : L) ⊤), bottomCone L) :=
  ⟨fun s => ⟨extendTop ⊥ s.1 0, fun a => by
      by_cases h : a ∈ Ioo (⊥ : L) ⊤
      · exact (extendZero_apply s.1 ⟨a, h⟩).symm ▸ s.2.1.1 _
      · exact (extendZero_of_notMem s.1 h).ge,
    fun a ha => (mem_of_extendZero_ne_zero ha).1, fun a b ha hb => by
      have ha' := mem_of_extendZero_ne_zero ha
      have hb' := mem_of_extendZero_ne_zero hb
      rw [extendZero_apply s.1 ⟨a, ha'⟩] at ha
      rw [extendZero_apply s.1 ⟨b, hb'⟩] at hb
      exact s.2.1.2 _ _ ha hb, (sum_extendZero s.1).trans_le s.2.2⟩,
    Continuous.subtype_mk (continuous_pi fun a => by
      by_cases h : a ∈ Ioo (⊥ : L) ⊤
      · exact (continuous_ball_apply (⟨a, h⟩ : Ioo (⊥ : L) ⊤)).congr fun s =>
          (extendZero_apply s.1 ⟨a, h⟩).symm
      · exact (continuous_const (y := (0 : ℝ))).congr fun s =>
          (extendZero_of_notMem s.1 h).symm) _⟩

theorem properInclusion_apply (s : coneBall (Ioo (⊥ : L) ⊤)) (a : Ioo (⊥ : L) ⊤) :
    (properInclusion s).1 a = s.1 a := extendZero_apply s.1 a

theorem properInclusion_apply_top (s : coneBall (Ioo (⊥ : L) ⊤)) : (properInclusion s).1 ⊤ = 0 :=
  extendZero_of_notMem s.1 fun h => h.2.false

theorem range_properInclusion : range (properInclusion (L := L)) = {s | s.1 ⊤ = 0} := by
  refine Subset.antisymm ?_ fun s (hs : s.1 ⊤ = 0) => ?_
  · rintro _ ⟨s, rfl⟩
    exact properInclusion_apply_top s
  · have h₀ : extendTop ⊥ (fun a : Ioo (⊥ : L) ⊤ => s.1 a) 0 = s.1 := funext fun a => by
      by_cases h : a ∈ Ioo (⊥ : L) ⊤
      · exact extendZero_apply (fun a => s.1 a) ⟨a, h⟩
      · rw [extendZero_of_notMem _ h]
        by_contra h'
        refine h ⟨s.2.2.1 a (Ne.symm h'), lt_top_iff_ne_top.2 fun h'' => h' ?_⟩
        rw [h'', hs]
    refine ⟨⟨fun a => s.1 a, ⟨fun a => s.2.1 a, fun a b ha hb => s.2.2.2.1 a b ha hb⟩, ?_⟩,
      Subtype.ext h₀⟩
    refine le_trans (le_of_eq ?_) s.2.2.2.2
    rw [← sum_extendZero, h₀]

theorem isClosedEmbedding_properInclusion : IsClosedEmbedding (properInclusion (L := L)) := by
  refine properInclusion.continuous.isClosedEmbedding fun s t h => Subtype.ext (funext fun a => ?_)
  rw [← properInclusion_apply, h, properInclusion_apply]

omit [Fintype (Ioo (⊥ : L) ⊤)] in
/-- The points of sum `1`. -/
theorem mem_bottomPart_empty {s : bottomCone L} : s ∈ bottomPart (∅ : Set L) ↔ ∑ a, s.1 a = 1 :=
  ⟨fun h => h.resolve_right fun h => h.1, Or.inl⟩

theorem mapsTo_properInclusion :
    MapsTo (properInclusion (L := L)) (coneLink (Ioo (⊥ : L) ⊤)) (bottomPart ∅) := fun s hs =>
  mem_bottomPart_empty.2 ((sum_extendZero s.1).trans hs)

omit [Fintype (Ioo (⊥ : L) ⊤)] in
theorem mem_boundary_of_top (hL : (⊥ : L) < ⊤) {s : bottomCone L} (h : s.1 ⊤ = 0) :
    s ∈ bottomPart (belowSet (⊥ : L)) :=
  Or.inr ⟨⟨⊥, le_rfl, hL, le_rfl⟩, fun a ha => ⟨a, bot_le, lt_top_iff_ne_top.2 fun h' =>
    ha (h' ▸ h), le_rfl⟩⟩

theorem properInclusion_ballMap (γ : L ≃o L) (s : coneBall (Ioo (⊥ : L) ⊤)) :
    properInclusion (ballMap (properMap γ) s) = coneOrderMap γ (properInclusion s) := by
  refine Subtype.ext (funext fun a => ?_)
  change extendTop ⊥ _ 0 a = extendTop ⊥ _ 0 (γ.symm a)
  by_cases h : a ∈ Ioo (⊥ : L) ⊤
  · refine (extendZero_apply _ ⟨a, h⟩).trans ?_
    exact (extendZero_apply s.1 ((properMap γ).symm ⟨a, h⟩)).symm
  · have h' : γ.symm a ∉ Ioo (⊥ : L) ⊤ := fun h' => h (by
      have := (properMap γ ⟨_, h'⟩).2
      change γ (γ.symm a) ∈ _ at this
      rwa [γ.apply_symm_apply] at this)
    rw [extendZero_of_notMem _ h, extendZero_of_notMem _ h']

variable {R : Type} [CommRing R] (M : ModuleCat.{0} R)

omit [Fintype (Ioo (⊥ : L) ⊤)] in
/-- The cohomology of the cone relative to the points of sum `1` vanishes. -/
theorem subsingleton_cohomology_bottomCone (hL : (⊥ : L) < ⊤) (n : ℕ) :
    Subsingleton (cohomology PUnit.{1} (bottomCone L) (bottomPart ∅) M n) := by
  classical
  let v : L → ℝ := Pi.single ⊤ 1
  have hv : ∑ a, v a = 1 := by simp [v]
  have hv₀ : ∀ a, 0 ≤ v a := fun a => by
    simp only [v, Pi.single_apply]
    split_ifs <;> norm_num
  have hv₁ : ∀ a, v a ≠ 0 → a = ⊤ := fun a ha => by_contra fun h => ha (Pi.single_eq_of_ne h _)
  have hsum : ∀ (t : ℝ) (s : L → ℝ),
      ∑ a, ((1 - t) * s a + t * v a) = (1 - t) * ∑ a, s a + t := fun t s => by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hv, mul_one]
  have hne : ∀ {t : ℝ} {s : L → ℝ} {a : L}, (1 - t) * s a + t * v a ≠ 0 → s a ≠ 0 ∨ a = ⊤ := by
    intro t s a h
    by_contra! h'
    rw [h'.1, mul_zero, zero_add] at h
    exact h'.2 (hv₁ a (right_ne_zero_of_mul h))
  let H : C(I × bottomCone L, bottomCone L) :=
    ⟨fun q => ⟨fun a => (1 - (q.1 : ℝ)) * q.2.1 a + q.1 * v a,
      fun a => add_nonneg (mul_nonneg (sub_nonneg.2 q.1.2.2) (q.2.2.1 a))
        (mul_nonneg q.1.2.1 (hv₀ a)),
      fun a ha => (hne ha).elim (q.2.2.2.1 a) fun h => h ▸ hL,
      fun a b ha hb => by
        rcases hne ha with ha | rfl
        · rcases hne hb with hb | rfl
          · exact q.2.2.2.2.1 a b ha hb
          · exact Or.inl le_top
        · exact Or.inr le_top,
      by
        rw [hsum]
        have h₁ := q.2.2.2.2.2
        have h₂ := sub_nonneg.2 q.1.2.2
        nlinarith⟩, by
      refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
      have := (continuous_cone_apply (L := L) a).comp (continuous_snd (X := I))
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul this).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)⟩
  let r : C(bottomCone L, bottomCone L) := ⟨fun s => H (1, s), by fun_prop⟩
  refine subsingleton_cohomology_of_homotopy (B := bottomPart ∅) (r := r)
    { toContinuousMap := H
      map_zero_left := fun s => Subtype.ext (funext fun a => by
        change (1 - ((0 : I) : ℝ)) * s.1 a + ((0 : I) : ℝ) * v a = s.1 a
        simp)
      map_one_left := fun s => rfl } (fun s => ?_) (fun t s hs => ?_) .rel M n
  · refine mem_bottomPart_empty.2 ((hsum _ _).trans ?_)
    simp
  · refine mem_bottomPart_empty.2 ((hsum _ _).trans ?_)
    rw [mem_bottomPart_empty.1 hs]
    ring

/-- **The first shift**: for `⊥ ≠ ⊤` there is an isomorphism of the cohomology of the cone of the
lattice relative to its boundary, in degree `m + 1`, with the cohomology of the pair of the cone
over the order complex of `(⊥, ⊤)` and its base, in degree `m`, that is compatible with the order
automorphisms. -/
theorem exists_coneBallEquiv (hL : (⊥ : L) < ⊤) (m : ℕ) :
    ∃ e : ConeClasses M (m + 1) L ≃ₗ[R]
        cohomology PUnit.{1} (coneBall (Ioo (⊥ : L) ⊤)) (coneLink (Ioo (⊥ : L) ⊤)) M m,
      ∀ (γ : L ≃o L) x, e (pairPull M (m + 1) (coneOrderMap γ) (mapsTo_coneOrderMap γ) x) =
        pairPull M m (ballMap (properMap γ)) (mapsTo_ballMap _) (e x) := by
  let P := Ioo (⊥ : L) ⊤
  let D : Set (bottomCone L) := bottomPart (belowSet ⊥)
  let T : Set (bottomCone L) := bottomPart ∅
  have hTD : T ⊆ D := bottomPart_mono (empty_subset _)
  let N : Set (bottomCone L) := {s | s.1 ⊤ = 0}
  have hN : IsClosed N := isClosed_eq (continuous_cone_apply ⊤) continuous_const
  have hND : N ⊆ D := fun s hs => mem_boundary_of_top hL hs
  have hDN : D ⊆ N ∪ T := fun s hs => by
    rcases hs with hs | ⟨-, hs⟩
    · exact Or.inr (Or.inl hs)
    · refine Or.inl (by_contra fun h => ?_)
      obtain ⟨b, -, hb, hb'⟩ := hs ⊤ h
      exact (hb'.trans_lt hb).false
  -- the connecting map
  let δ := (cohomologyInConnecting PUnit.{1} .rel hTD M m).hom
  have hδ : Function.Bijective δ := by
    have h₁ := subsingleton_cohomology_bottomCone (L := L) M hL m
    have h₂ := subsingleton_cohomology_bottomCone (L := L) M hL (m + 1)
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨y, rfl⟩ := (exact_cohomologyToIn_connecting PUnit.{1} .rel hTD M m x).1 hx
      rw [Subsingleton.elim y 0, map_zero]
    · exact (exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel hTD M m y).1
        (Subsingleton.elim _ _)
  -- the inclusion of the smaller cone
  let ι : C(coneBall P, bottomCone L) := properInclusion
  have hι : IsClosedEmbedding ι := isClosedEmbedding_properInclusion
  have hιN : range ι = N := range_properInclusion
  have ι₁ : MapsTo ι univ D := fun s _ => hND (hιN ▸ mem_range_self s)
  have ι₂ : MapsTo ι (coneLink P) T := mapsTo_properInclusion
  let b := innerPull M m ι (subset_univ (coneLink P)) hTD ι₁ ι₂
  have hb : Function.Bijective b := by
    have h₁ := bijective_cohomologyInMap_excision M m (A₁ := D) (B₁ := T) (A₂ := N)
      (B₂ := N ∩ T) hN (isClosed_bottomPart _) hTD inter_subset_left hND inter_subset_right
      (fun s hs => (hDN hs).elim Or.inl Or.inr) subset_rfl
    have hpre : ι ⁻¹' (N ∩ T) = coneLink P := by
      ext s
      refine ⟨fun h => ?_, fun h => ⟨hιN ▸ mem_range_self s, ι₂ h⟩⟩
      exact (sum_extendZero s.1).symm.trans (mem_bottomPart_empty.1 h.2)
    have h₂ := bijective_cohomologyInMap_of_isClosedEmbedding M m (g := ι) hι (S := N)
      (B := N ∩ T) hιN inter_subset_left (B' := coneLink P) hpre
    have h₃ : (b : _ → _) = innerPull M m ι (subset_univ (coneLink P))
        (inter_subset_left : N ∩ T ⊆ N) (fun s _ => hιN ▸ mem_range_self s) hpre.ge ∘
        innerPull M m (ContinuousMap.id _) (inter_subset_left : N ∩ T ⊆ N) hTD hND
          inter_subset_right := funext fun x =>
      (innerPull_innerPull (fun _ => rfl) _ _ _ _ _ _ x).symm
    rw [h₃]
    exact h₂.comp h₁
  -- the group of the pair
  let c := (cohomologyToIn PUnit.{1} .rel (subset_univ (coneLink P)) M m).hom
  have hc : Function.Bijective c := by
    have := isIso_cohomologyToIn_univ PUnit.{1} .rel M m (coneLink P)
    exact ConcreteCategory.bijective_of_isIso
      (cohomologyToIn PUnit.{1} .rel (subset_univ (coneLink P)) M m)
  let e := (LinearEquiv.ofBijective δ hδ).symm ≪≫ₗ LinearEquiv.ofBijective b hb ≪≫ₗ
    (LinearEquiv.ofBijective c hc).symm
  have he : ∀ x y, b x = c y → e (δ x) = y := fun x y h => by
    change (LinearEquiv.ofBijective c hc).symm (b ((LinearEquiv.ofBijective δ hδ).symm (δ x))) = y
    have h₁ : (LinearEquiv.ofBijective δ hδ).symm (δ x) = x :=
      (LinearEquiv.ofBijective δ hδ).symm_apply_apply x
    rw [h₁, h]
    exact (LinearEquiv.ofBijective c hc).symm_apply_apply y
  refine ⟨e, fun γ x => ?_⟩
  obtain ⟨x, rfl⟩ := hδ.2 x
  obtain ⟨y, hy⟩ := hc.2 (b x)
  have g₁ : MapsTo (coneOrderMap γ) D D := mapsTo_coneOrderMap γ
  have g₂ : MapsTo (coneOrderMap γ) T T := fun s hs => mem_bottomPart_empty.2
    ((Equiv.sum_comp γ.symm.toEquiv s.1).trans (mem_bottomPart_empty.1 hs))
  have h₁ : pairPull M (m + 1) (coneOrderMap γ) g₁ (δ x) =
      δ (innerPull M m (coneOrderMap γ) hTD hTD g₁ g₂ x) :=
    pairPull_connecting (coneOrderMap γ) hTD hTD g₁ g₂ x
  refine (congrArg e h₁).trans ?_
  rw [he x y hy.symm]
  refine he _ _ ?_
  let k : C(coneBall P, bottomCone L) := (coneOrderMap γ).comp ι
  have h₂ : c (pairPull M m (ballMap (properMap γ)) (mapsTo_ballMap _) y) =
      innerPull M m (ballMap (properMap γ)) (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
        (mapsTo_ballMap _) (c y) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyMap_comp_cohomologyToIn
      (G := PUnit.{1}) (k := .rel) (M := M) (n := m) (ballMap (properMap γ)).continuous
      (punit_equivariant _) (hBA := subset_univ (coneLink P))
      (hBA' := subset_univ (coneLink P)) (mapsTo_univ _ _) (mapsTo_ballMap _))) y
  rw [h₂, hy]
  exact (innerPull_innerPull (f := ι) (k := k) (fun _ => rfl) ι₁ ι₂ g₁ g₂ (g₁.comp ι₁) (g₂.comp ι₂)
    x).trans (innerPull_innerPull (g := ι) (k := k) (fun s => properInclusion_ballMap γ s)
      (mapsTo_univ _ _) (mapsTo_ballMap _) ι₁ ι₂ (g₁.comp ι₁) (g₂.comp ι₂) x).symm

omit [Fintype (Ioo (⊥ : L) ⊤)] in
/-- **The cohomology of the cone of a lattice and the reduced cohomology of its proper part**: for a
finite lattice `L` with `⊥ ≠ ⊤` and `n = d + 2` there is an isomorphism
`Ȟⁿ(bottomCone L, ∂; M) ≅ H̃ᵈ(Δ(⊥, ⊤); M)` that is compatible with the order automorphisms
of `L`. -/
theorem exists_coneReducedEquiv (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
    (hL : (⊥ : L) < ⊤) (n : ℕ) (d : ℤ) (h : d + 2 = n) :
    ∃ e : ConeClasses (ModuleCat.of R M) n L ≃ₗ[R]
        augCellCohomology R M (nerve (Ioo (⊥ : L) ⊤)) d,
      ∀ (γ : L ≃o L) x,
        e (pairPull (ModuleCat.of R M) n (coneOrderMap γ) (mapsTo_coneOrderMap γ) x) =
          orderReducedMap R M (properMap γ) d (e x) := by
  let _ : Fintype (Ioo (⊥ : L) ⊤) := Fintype.ofFinite _
  cases n with
  | zero =>
    have h₁ : Subsingleton (ConeClasses (ModuleCat.of R M) 0 L) := by
      have h₂ := subsingleton_cohomology_bottomCone (L := L) (ModuleCat.of R M) hL 0
      refine subsingleton_of_forall_eq 0 fun x => ?_
      refine injective_cohomologyMapOfSubset_zero (G := PUnit.{1}) .rel
        (bottomPart_mono (empty_subset (belowSet (⊥ : L)))) (ModuleCat.of R M) ?_
      exact Subsingleton.elim _ _
    have h₂ := subsingleton_augCellCohomology_of_lt R M (nerve (Ioo (⊥ : L) ⊤)) (d := d)
      (by push_cast at h; lia)
    exact ⟨⟨⟨⟨0, fun _ _ => Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩, 0,
      fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
        fun _ _ => Subsingleton.elim _ _⟩
  | succ m =>
    obtain ⟨e₁, h₁⟩ := exists_coneBallEquiv (L := L) (ModuleCat.of R M) hL m
    obtain ⟨e₂, h₂⟩ := exists_conePairReducedEquiv (Ioo (⊥ : L) ⊤) R M m d
      (by push_cast at h; lia)
    refine ⟨e₁ ≪≫ₗ e₂, fun γ x => ?_⟩
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h₁, h₂]

end TopComb.EquivariantGM
