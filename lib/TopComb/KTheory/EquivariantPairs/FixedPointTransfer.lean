module

public import TopComb.KTheory.EquivariantDegrees.ClopenDecomposition
public import TopComb.KTheory.EquivariantPairs.CyclicLocalization
public import TopComb.KTheory.EquivariantPairs.InducedSpaces

/-!
# The transfer and fixed points

Let `S` be a finite discrete `G`-set and let `p : S × X → X` be the projection. For an element `z`
of `K_G(S × X)` which is supported on the fixed points of `S` the transfer `p_!(z)` is the sum of
the restrictions of `z` to the subspaces `{s} × X`, `s ∈ S^G`
(`TopComb.BurnsideRing.pushK_fixedClass_mul`).

If `G` is cyclic and acts trivially on the compact Hausdorff space `X`, then for each element `z`
the difference between `p_!(z)` and this sum is annihilated by an Euler class of a representation
without trivial direct summand (`TopComb.BurnsideRing.exists_euler_smul_pushK_eq`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology MulAction TopComb.ExteriorCharacters
open scoped MonoidalCategory TensorProduct Classical

namespace TauCeti.SplitK0

universe w₁ v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] [EssentiallySmall.{w₁} C] [Preadditive C]
  [HasBinaryBiproducts C] [HasZeroObject C]

/-- The class of the image of a sum of orthogonal idempotents. -/
theorem of_eq_sum_of_split {J : Type*} [Fintype J] {X Y : C} {P : J → C} {e : X ⟶ X}
    {i : Y ⟶ X} {p : X ⟶ Y} (h1 : i ≫ p = 𝟙 Y) (h2 : p ≫ i = e) {c : J → (X ⟶ X)}
    {i' : ∀ j, P j ⟶ X} {p' : ∀ j, X ⟶ P j} (h1' : ∀ j, i' j ≫ p' j = 𝟙 _)
    (h2' : ∀ j, p' j ≫ i' j = c j) (hc : ∀ j k, j ≠ k → c j ≫ c k = 0) (hs : ∑ j, c j = e) :
    (of Y : SplitK0.{w₁} C) = ∑ j, of (P j) := by
  have h3 (j : J) : i' j ≫ c j = i' j := by
    rw [← h2' j, ← Category.assoc, h1', Category.id_comp]
  have h4 (j k : J) (h : j ≠ k) : i' j ≫ c k = 0 := by
    rw [← h3 j, Category.assoc, hc j k h, comp_zero]
  have h5 (j : J) : i' j ≫ e = i' j := by
    rw [← hs, Preadditive.comp_sum, Finset.sum_eq_single j (fun k _ hk ↦ h4 j k hk.symm)
      fun h ↦ absurd (Finset.mem_univ j) h, h3]
  refine of_eq_sum_of_orthogonal _ (fun j ↦ i ≫ p' j) (fun j ↦ i' j ≫ p) ?_ fun j k ↦ ?_
  · have h6 (j : J) : (i ≫ p' j) ≫ i' j ≫ p = i ≫ c j ≫ p := by
      rw [← h2' j]
      simp only [Category.assoc]
    rw [Finset.sum_congr rfl fun j _ ↦ h6 j, ← Preadditive.comp_sum, ← Preadditive.sum_comp, hs,
      ← h2, Category.assoc, h1, Category.comp_id, h1]
  · have h6 : (i' j ≫ p) ≫ i ≫ p' k = i' j ≫ p' k := by
      rw [Category.assoc, reassoc_of% h2, ← Category.assoc, h5]
    rw [h6]
    split_ifs with h
    · subst h
      exact h1' j
    · have h7 : c k ≫ p' k = p' k := by
        rw [← h2' k, Category.assoc, h1', Category.comp_id]
      rw [← h7, ← Category.assoc, h4 j k h, zero_comp]

end TauCeti.SplitK0

namespace TopComb.BurnsideRing

universe u v w u' v'

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]
variable {S : Type} [MulAction G S] [Finite S] [TopologicalSpace S] [DiscreteTopology S]

omit [DiscreteTopology S] in
/-- The transfer is linear over the representation ring. -/
theorem pushK_smul (r : repRing ℂ G) (z : ContinuousK G (S × X)) :
    pushK X S (r • z) = r • pushK X S z := by
  rw [Algebra.smul_def, Algebra.smul_def, ← pushK_mul]
  exact congrArg (fun a ↦ pushK X S (a * z))
    (pullContinuousK_productBundleK (sndMap S X) continuous_snd r).symm

/-- The inclusion of `X` as the subspace `{s} × X` for a fixed point `s`. -/
def pointIncl (X : Type v) [MulAction G X] (s : S) (hs : ∀ g : G, g • s = s) : X →[G] S × X where
  toFun x := (s, x)
  map_smul' g _ := Prod.ext (hs g).symm rfl

omit [Finite S] [DiscreteTopology S] in
theorem continuous_pointIncl (s : S) (hs : ∀ g : G, g • s = s) :
    Continuous (pointIncl X s hs) := Continuous.prodMk_right s

/-- The restriction of a class to the subspace `{s} × X`. -/
abbrev atPoint (s : S) (hs : ∀ g : G, g • s = s) : ContinuousK G (S × X) →+* ContinuousK G X :=
  pullContinuousK (pointIncl X s hs) (continuous_pointIncl s hs)

omit [Finite S] in
theorem pointClass_mul (s : S) (hs : ∀ g : G, g • s = s) (z : ContinuousK G (S × X)) :
    (pointFunction (X := X) S s hs).cutClass * z =
      (pointFunction (X := X) S s hs).cutClass * sndK S (atPoint s hs z) := by
  let A : SubMulAction G (S × X) := ⟨{z | z.1 ≠ s}, fun g z hz h ↦ hz
    (smul_left_cancel g (h.trans (hs g).symm))⟩
  let j : A →[G] S × X := ⟨Subtype.val, fun _ _ ↦ rfl⟩
  have hs' : IsClopen {z : S × X | z.1 = s} := (isClopen_discrete {s}).preimage continuous_fst
  have hr : Set.range (pointIncl X s hs) = {z : S × X | z.1 = s} :=
    Set.ext fun z ↦ ⟨by rintro ⟨x, rfl⟩; rfl, fun h ↦ ⟨z.2, Prod.ext h.symm rfl⟩⟩
  have hd : IsClopenDecomposition (pointIncl X s hs) j := by
    refine ⟨?_, hs'.compl.isOpen.isOpenEmbedding_subtypeVal, ?_⟩
    · exact ⟨isEmbedding_prodMkRight s, hr ▸ hs'.isOpen⟩
    · have h2 : Set.range j = {z : S × X | z.1 = s}ᶜ := Subtype.range_coe
      rw [hr, h2]
      exact isCompl_compl
  let χ := pointFunction (X := X) S s hs
  refine eq_of_pull_eq hd ?_ ?_
  · rw [map_mul, map_mul]
    refine congrArg _ ?_
    exact ((pullContinuousK_comp (pointIncl X s hs) (continuous_pointIncl s hs) (sndMap S X)
      continuous_snd (atPoint s hs z)).symm.trans (pullContinuousK_id (atPoint s hs z))).symm
  · have h1 : pullContinuousK j hd.right.continuous χ.cutClass = 0 := by
      let j' : A →ₑ[MonoidHom.id G] S × X := ⟨j, j.map_smul'⟩
      refine (resK_id j hd.right.continuous j' hd.right.continuous (fun _ ↦ rfl) _).symm.trans ?_
      exact χ.resK_cutClass_of_zero j' hd.right.continuous fun y ↦ ite_eq_right y.2
    rw [map_mul, map_mul, h1, zero_mul, zero_mul]

theorem pushK_pointClass_mul (s : S) (hs : ∀ g : G, g • s = s) (z : ContinuousK G (S × X)) :
    pushK X S ((pointFunction (X := X) S s hs).cutClass * z) = atPoint s hs z := by
  rw [pointClass_mul, mul_comm, pushK_mul, pushK_pointClass, mul_one]

variable (G S X) in
/-- The characteristic function of `S^G × X`. -/
def fixedFunction : CutFunction G (S × X) where
  toFun z := if z.1 ∈ fixedPoints G S then 1 else 0
  continuous_toFun := (continuous_of_discreteTopology (f := fun t : S ↦
    (if t ∈ fixedPoints G S then 1 else 0 : ℂ))).comp continuous_fst
  map_smul g z := by
    have h : g • z.1 ∈ fixedPoints G S ↔ z.1 ∈ fixedPoints G S := by
      constructor
      · intro h
        have h1 := h g⁻¹
        rw [inv_smul_smul] at h1
        rwa [h1]
      · intro h
        rwa [h g]
    simp only [Prod.smul_fst, h]
  mul_self z := by split_ifs <;> simp

omit [Finite S] in
theorem cutClass_fixedFunction [Fintype (fixedPoints G S)] :
    (fixedFunction G X S).cutClass =
      ∑ s : fixedPoints G S, (pointFunction (X := X) S (s : S) s.2).cutClass := by
  let χ (s : fixedPoints G S) := pointFunction (X := X) S (s : S) s.2
  let ψ := fixedFunction G X S
  obtain ⟨i, p, h1, h2⟩ := SplitK0.exists_idemImage ψ.endo ψ.endo_idem
  choose i' p' h1' h2' using fun s ↦ SplitK0.exists_idemImage (χ s).endo (χ s).endo_idem
  refine SplitK0.of_eq_sum_of_split h1 h2 h1' h2' (fun s t hst ↦ ?_) ?_
  · refine hom_ext_onFibre fun z ↦ ?_
    rw [onFibre_comp, CutFunction.onFibre_endo, CutFunction.onFibre_endo]
    refine (smul_id_comp_smul_id _ _ _).trans ((congrArg (· • _) ?_).trans (zero_smul _ _))
    change (if z.1 = (s : S) then 1 else 0 : ℂ) * (if z.1 = (t : S) then 1 else 0 : ℂ) = 0
    split_ifs with h3 h4
    · exact absurd (Subtype.ext (h3.symm.trans h4)) hst
    all_goals simp
  · refine hom_ext_onFibre fun z ↦ ?_
    rw [onFibre_sum, CutFunction.onFibre_endo, Finset.sum_congr rfl fun s _ ↦
      CutFunction.onFibre_endo (χ s) z]
    refine Finset.sum_smul.symm.trans (congrArg (· • _) ?_)
    change ∑ s : fixedPoints G S, (if z.1 = (s : S) then 1 else 0 : ℂ) =
      if z.1 ∈ fixedPoints G S then 1 else 0
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨z.1, h⟩]
      · exact ite_eq_left rfl
      · exact fun t _ ht ↦ ite_eq_right fun h' ↦ ht (Subtype.ext h'.symm)
      · exact fun h' ↦ absurd (Finset.mem_univ _) h'
    · exact Finset.sum_eq_zero fun t _ ↦ ite_eq_right fun h' : z.1 = t ↦ h (h' ▸ t.2)

/-- The transfer of an element which is supported on the fixed points of `S`. -/
theorem pushK_fixedClass_mul [Fintype (fixedPoints G S)] (z : ContinuousK G (S × X)) :
    pushK X S ((fixedFunction G X S).cutClass * z) =
      ∑ s : fixedPoints G S, atPoint (s : S) s.2 z := by
  rw [cutClass_fixedFunction, Finset.sum_mul, map_sum]
  exact Finset.sum_congr rfl fun s _ ↦ pushK_pointClass_mul _ _ z

/-- **The transfer after localization.** For a cyclic group which acts trivially on the compact
Hausdorff space `Y` the transfer along `S × Y → Y` is the sum of the restrictions to the subspaces
`{s} × Y` for the fixed points `s ∈ S`, up to elements which are annihilated by an Euler class. -/
theorem exists_euler_smul_pushK_eq [Finite G] [IsCyclic G] {Y : Type v} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [Fintype (fixedPoints G S)]
    (z : ContinuousK G (S × TrivialGSpace G Y)) : ∃ e ∈ eulerSubmonoid ℂ G,
      e • pushK (TrivialGSpace G Y) S z =
        e • ∑ s : fixedPoints G S, atPoint (X := TrivialGSpace G Y) (s : S) s.2 z := by
  let Y' := TrivialGSpace G Y
  let ψ := fixedFunction G Y' S
  let A := TrivialGSpace G (fixedPoints G S × Y)
  let i : A →[G] S × Y' := ⟨fun a ↦ (a.1, a.2), fun g a ↦ Prod.ext (a.1.2 g).symm rfl⟩
  have hi : IsClosedEmbedding i := by
    refine (IsClosedEmbedding.subtypeVal (isClosed_discrete _)).prodMap
      (IsClosedEmbedding.id (X := Y))
  have hA : Set.range i = fixedPoints G (S × Y') := by
    refine Set.ext fun z ↦ ⟨?_, fun h ↦ ⟨(⟨z.1, fun g ↦ congrArg Prod.fst (h g)⟩, z.2), rfl⟩⟩
    rintro ⟨a, rfl⟩ g
    exact Prod.ext (a.1.2 g) rfl
  have h1 : pullContinuousK i hi.continuous ((1 - ψ.cutClass) * z) = 0 := by
    have h2 : pullContinuousK i hi.continuous ψ.cutClass = 1 := by
      let i' : A →ₑ[MonoidHom.id G] S × Y' := ⟨i, i.map_smul'⟩
      refine (resK_id i hi.continuous i' hi.continuous (fun _ ↦ rfl) _).symm.trans ?_
      exact ψ.resK_cutClass_of_one i' hi.continuous fun a ↦ ite_eq_left a.1.2
    rw [map_mul, map_sub, map_one, h2, sub_self, zero_mul]
  have : ContinuousConstSMul G S := ⟨fun _ ↦ continuous_of_discreteTopology⟩
  have : ContinuousConstSMul G Y' := ⟨fun _ ↦ continuous_id⟩
  obtain ⟨e, he, h2⟩ := exists_euler_smul_eq_zero hi hA h1
  refine ⟨e, he, ?_⟩
  rw [← pushK_fixedClass_mul, ← sub_eq_zero, ← smul_sub, ← map_sub]
  have h3 : z - ψ.cutClass * z = (1 - ψ.cutClass) * z := by rw [sub_mul, one_mul]
  rw [h3, ← pushK_smul, h2, map_zero]

end TopComb.BurnsideRing
