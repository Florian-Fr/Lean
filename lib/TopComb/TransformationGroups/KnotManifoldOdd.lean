module

public import TopComb.TransformationGroups.KnotManifoldRoots
public import TopComb.TransformationGroups.KnotManifoldSuspension
public import TopComb.TransformationGroups.KnotManifoldThree
public import TopComb.TransformationGroups.KnotManifoldTheorem

/-!
# The integral cohomology of knot manifolds for odd `n`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Theorem V.11.5 (p. 291). Let `Σ ⊂ S³` be a locally flat knot, let `n ≥ 3` be odd, and let `M` be the
amenable `O(n)`-space over `D⁴` with fixed set `Σ`, given by a Gram family with off-diagonal entry
`w` on `S³`. Then `N = P(w, ℝ) = {(x, a, b) | (a + ib)² = w(x)}` is the double covering of `S³`
branched along `Σ`. Let `U ⊂ M` be a linear disk around a point of `Σ`.

* `TopComb.KnotChart.exists_equiv_pairs`: `Ȟʲ⁺ⁿ⁻¹(M - U; ℤ) ≅ Ȟʲ(N - V, Σ - V; ℤ)` for the
  corresponding open cell `V ⊂ N`, and `Ȟʲ(M - U; ℤ) = 0` for `0 < j < n - 1`.
-/

@[expose] public section

noncomputable section

open Set Function Topology MulAction Matrix Module TauCeti TopComb.Cech Metric

namespace TopComb

open AlexanderDuality

universe v

namespace KnotChart

variable {n : ℕ} (hn : 2 ≤ n) {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {S : C(X, gramCone)} {B A : Set X} {k : ℕ} (φ : KnotChart n S B A k)

/-- The part of the branched double covering over the range of the chart. -/
def rootsCell : Set (ParallelPairs (GramSpace.offDiag S B) ℝ) :=
  {p | ((ParallelPairs.base _ _ p : B) : X) ∈ range φ.j}

/-- The function `w` on `B - U*`. -/
abbrev complOffDiag : C((Subtype.val ⁻¹' B : Set φ.Compl), ℂ) :=
  GramSpace.offDiag φ.complFamily (Subtype.val ⁻¹' B)

section Roots

omit [CompactSpace X] [T2Space X]

theorem isEmbedding_roots : IsEmbedding fun q : ParallelPairs φ.complOffDiag ℝ =>
    ((q.1.1.1.1 : X), q.1.2) :=
  ((IsEmbedding.subtypeVal.comp .subtypeVal).prodMap .id).comp .subtypeVal

theorem isEmbedding_roots' : IsEmbedding fun p : ↥(φ.rootsCell)ᶜ => ((p.1.1.1 : X), p.1.1.2) :=
  ((IsEmbedding.subtypeVal.prodMap .id).comp .subtypeVal).comp .subtypeVal

theorem range_roots : (range fun q : ParallelPairs φ.complOffDiag ℝ =>
    ((q.1.1.1.1 : X), q.1.2)) = range fun p : ↥(φ.rootsCell)ᶜ => ((p.1.1.1 : X), p.1.1.2) := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨⟨⟨(⟨q.1.1.1.1, q.1.1.2⟩, q.1.2), q.2⟩, q.1.1.1.2⟩, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨⟨(⟨⟨p.1.1.1.1, p.2⟩, p.1.1.1.2⟩, p.1.1.2), p.1.2⟩, rfl⟩

/-- The double covering of `B - U*` is the complement of the cell in that of `B`. -/
def rootsHomeomorph : ParallelPairs φ.complOffDiag ℝ ≃ₜ ↥(φ.rootsCell)ᶜ :=
  homeomorphOfRangeEq φ.isEmbedding_roots φ.isEmbedding_roots' φ.range_roots

theorem rootsHomeomorph_preimage : φ.rootsHomeomorph ⁻¹'
    (Subtype.val ⁻¹' (ParallelPairs.zeros (GramSpace.offDiag S B) ℝ ∩ (φ.rootsCell)ᶜ)) =
      ParallelPairs.zeros φ.complOffDiag ℝ :=
  homeomorphOfRangeEq_preimage φ.isEmbedding_roots φ.isEmbedding_roots' φ.range_roots
    (T := {z | (S z.1).1.2 = 0}) rfl (by
      ext p
      exact ⟨fun h => ⟨h, p.2⟩, fun h => h.1⟩)

end Roots

variable {R : Type v} [CommRing R] {M : ModuleCat.{v} R}
  (hB : IsClosed B) (hAB : A ⊆ B) (h : IsGramFamily B A S) {x : X} (hx : x ∈ A)
  (hxj : x ∉ range φ.j)
  (hBx : IsAcyclicPair M ↥(Subtype.val ⁻¹' range φ.j : Set B)ᶜ (Subtype.val ⁻¹' {⟨x, hAB hx⟩}))
  (hAx : IsAcyclicPair M ↥(Subtype.val ⁻¹' range φ.j : Set A)ᶜ (Subtype.val ⁻¹' {⟨x, hx⟩}))
  (hBc : IsOpenCell (k + 3) Bᶜ)

include hB hAB h hx hxj hBx hAx hBc in
/-- **The cohomology of the complement of the linear disk for odd `n`**: with `n = m + 1`, `m > 0`
even, `Ȟʲ⁺ᵐ(M - U) ≅ Ȟʲ(N - V, Q - V)`, where `N` is the branched double covering, `V` its part over
the disk and `Q` its part over the knot; and `Ȟʲ(M - U) = 0` for `0 < j < m`. -/
theorem exists_equiv_pairs {m : ℕ} (hm : m ≠ 0) (he : Even m) (hnm : n = m + 1) :
    (∀ j, j ≠ 0 → j < m → Subsingleton (cohomology PUnit.{1}
      ↥(Pullback.fst _ ⁻¹' range φ.j : Set (GramSpace hn S))ᶜ ∅ M j)) ∧
    ∀ j, Nonempty (cohomology PUnit.{1} ↥(φ.rootsCell)ᶜ
      (Subtype.val ⁻¹' (ParallelPairs.zeros (GramSpace.offDiag S B) ℝ ∩ (φ.rootsCell)ᶜ)) M j ≃ₗ[R]
        cohomology PUnit.{1} ↥(Pullback.fst _ ⁻¹' range φ.j : Set (GramSpace hn S))ᶜ ∅ M
          (j + m)) := by
  have hBc' : IsClosed (Subtype.val ⁻¹' B : Set φ.Compl) := hB.preimage continuous_subtype_val
  have : CompactSpace (Subtype.val ⁻¹' B : Set φ.Compl) :=
    isCompact_iff_compactSpace.1 hBc'.isCompact
  have h₁ := φ.isAcyclicPair_boundary_zeros (M := M) hAB h hx hxj hBx hAx
  have h₂ : IsShift M m (ParallelPairs.zeros φ.complOffDiag ℝ)
      (ParallelPairs.zeros φ.complOffDiag (EuclideanSpace ℝ (Fin (m + 1)))) :=
    ParallelPairs.isShift_zeros (ParallelPairs.isAcyclicPair_euclideanSpace_of_even hm he h₁)
  subst hnm
  let p₀ : GramSpace hn φ.complFamily := GramSpace.mk ⟨x, hxj⟩ 0 (by
    have h₀ := h.zero x hx
    rw [pairGram_zero]
    exact Prod.ext h₀.symm (norm_le_zero_iff.1 ((S x).2.trans h₀.le)).symm)
  have h₃ : IsAcyclicPair M ({p | (φ.complFamily (Pullback.fst _ p)).1.1 = 0} :
      Set (GramSpace hn φ.complFamily)) (Subtype.val ⁻¹' {p₀}) :=
    GramSpace.isAcyclicPair_zeros_singleton (p := p₀) (h.zero _ hx)
      (φ.isAcyclicPair_zeros_point h hx hxj hAx)
  have hcl : IsClosed ({p | (φ.complFamily (Pullback.fst _ p)).1.1 = 0} :
      Set (GramSpace hn φ.complFamily)) := isClosed_eq (by fun_prop) continuous_const
  have e₁ (j : ℕ) : Nonempty (cohomology PUnit.{1} _
      (ParallelPairs.zeros φ.complOffDiag (EuclideanSpace ℝ (Fin (m + 1)))) M j ≃ₗ[R]
        cohomology PUnit.{1} (GramSpace hn φ.complFamily) {p₀} M j) := by
    obtain ⟨e⟩ := GramSpace.nonempty_zerosEquiv (hn := hn) (S := φ.complFamily) hBc'
      (fun y hy => h.boundary _ hy) (fun y hy => h.interior _ hy)
      (φ.isAcyclicPair_base (M := M) hB hBc) j
    exact ⟨e.trans (LinearEquiv.ofBijective _
      (bijective_restrictMap (singleton_subset_iff.2 (h.zero _ hx)) hcl h₃ j))⟩
  have e₂ (j : ℕ) (hj : j ≠ 0) : Nonempty (cohomology PUnit.{1} _
      (ParallelPairs.zeros φ.complOffDiag (EuclideanSpace ℝ (Fin (m + 1)))) M j ≃ₗ[R]
        cohomology PUnit.{1} ↥(Pullback.fst _ ⁻¹' range φ.j : Set (GramSpace hn S))ᶜ ∅ M j) :=
    ⟨((e₁ j).some.trans (pointedCohomologyEquiv M p₀ hj)).trans
      (cohomologyIsoOfHomeomorph .rel M j (φ.complHomeomorph hn) preimage_empty).toLinearEquiv.symm⟩
  refine ⟨fun j hj hjm => ?_, fun j => ?_⟩
  · have := h₂.1 j hjm
    exact (e₂ j hj).some.symm.toEquiv.subsingleton
  · exact ⟨((cohomologyIsoOfHomeomorph .rel M j φ.rootsHomeomorph
      φ.rootsHomeomorph_preimage).toLinearEquiv.trans (h₂.2 j).some).trans
        (e₂ (j + m) (by omega)).some⟩

/-- The point of the branched double covering over a point of the knot. -/
def rootsPoint : ParallelPairs (GramSpace.offDiag S B) ℝ :=
  ⟨(⟨x, hAB hx⟩, 0, 0), by
    have hw : GramSpace.offDiag S B ⟨x, hAB hx⟩ = 0 :=
      norm_le_zero_iff.1 ((S x).2.trans (h.zero x hx).le)
    simp only [hw]
    simp⟩

omit [CompactSpace X] [T2Space X] in
theorem rootsPoint_mem :
    rootsPoint hAB h hx ∈ ParallelPairs.zeros (GramSpace.offDiag S B) ℝ :=
  norm_le_zero_iff.1 ((S x).2.trans (h.zero x hx).le)

include hxj hAx in
omit [CompactSpace X] [T2Space X] in
theorem isAcyclicPair_rootsPoint : IsAcyclicPair M
    (Subtype.val ⁻¹' (ParallelPairs.zeros (GramSpace.offDiag S B) ℝ ∩ (φ.rootsCell)ᶜ) :
      Set ↥(φ.rootsCell)ᶜ) (Subtype.val ⁻¹' (Subtype.val ⁻¹' {rootsPoint hAB h hx})) := by
  let Q : Set ↥(φ.rootsCell)ᶜ :=
    Subtype.val ⁻¹' (ParallelPairs.zeros (GramSpace.offDiag S B) ℝ ∩ (φ.rootsCell)ᶜ)
  have hQ (q : Q) : q.1.1.1.2 = ((0, 0) : ℝ × ℝ) :=
    Prod.ext (ParallelPairs.eq_zero_of_mem_zeros q.2.1).1
      (ParallelPairs.eq_zero_of_mem_zeros q.2.1).2
  have hj : IsEmbedding fun q : Q => (q.1.1.1.1 : X) := by
    have h₁ := φ.isEmbedding_roots'.comp (IsEmbedding.subtypeVal (p := (· ∈ Q)))
    refine .of_comp (g := fun x : X => (x, ((0, 0) : ℝ × ℝ))) (continuous_fst.comp h₁.continuous)
      (by fun_prop) ?_
    convert h₁ using 1
    exact funext fun q => Prod.ext rfl (hQ q).symm
  refine (φ.isAcyclicPair_zeros_point h hx hxj hAx).of_isEmbedding (X := X)
    (i := fun a => a.1.1) (T := {x}) (IsEmbedding.subtypeVal.comp .subtypeVal) hj ?_ ?_ ?_
  · ext z
    constructor
    · rintro ⟨a, rfl⟩
      have ha := (family_eq_zero_iff h _).1 a.2
      exact ⟨⟨⟨rootsPoint hAB h ha, a.1.2⟩, rootsPoint_mem hAB h ha, a.1.2⟩, rfl⟩
    · rintro ⟨q, rfl⟩
      refine ⟨⟨⟨_, q.1.2⟩, ?_⟩, rfl⟩
      exact (h.boundary _ q.1.1.1.1.2).symm.trans (norm_eq_zero.2 q.2.1)
  · ext a
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  · ext q
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · exact Subtype.ext (Prod.ext (Subtype.ext hq) (hQ q))
    · exact congrArg (fun p : ParallelPairs (GramSpace.offDiag S B) ℝ => (p.1.1 : X)) hq

end KnotChart

section Odd

variable {n : ℕ} (hn : 2 ≤ n) {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {S : C(X, gramCone)} {B A : Set X} (φ : KnotChart n S B A 1)
  (hB : IsClosed B) (hAB : A ⊆ B) (h : IsGramFamily B A S) {x : X} (hx : x ∈ A)
  (hxj : x ∉ range φ.j)
  (hB₂ : IsAcyclicPair (Smith.fieldCoeff.{0, 0} (ZMod 2))
    ↥(Subtype.val ⁻¹' range φ.j : Set B)ᶜ (Subtype.val ⁻¹' {⟨x, hAB hx⟩}))
  (hA₂ : IsAcyclicPair (Smith.fieldCoeff.{0, 0} (ZMod 2))
    ↥(Subtype.val ⁻¹' range φ.j : Set A)ᶜ (Subtype.val ⁻¹' {⟨x, hx⟩}))
  (hBZ : IsAcyclicPair intCoeff.{0}
    ↥(Subtype.val ⁻¹' range φ.j : Set B)ᶜ (Subtype.val ⁻¹' {⟨x, hAB hx⟩}))
  (hAZ : IsAcyclicPair intCoeff.{0}
    ↥(Subtype.val ⁻¹' range φ.j : Set A)ᶜ (Subtype.val ⁻¹' {⟨x, hx⟩}))
  (hBc : IsOpenCell 4 Bᶜ)
  (hN : IsLocallyEuclidean 3 (ParallelPairs (GramSpace.offDiag S B) ℝ))

include φ hB h hxj hB₂ hA₂ hBZ hAZ hBc hN in
/-- **The integral cohomology of `W(S)` for a knot in dimension three and odd `n`** (Bredon,
*Introduction to Compact Transformation Groups*, the proof of Theorem V.11.5, pp. 291–293):
`Ȟⁱ(W(S); ℤ) = 0` for `i ≠ 0, n + 1, 2n + 1`, `Ȟⁿ⁺¹(W(S); ℤ) ≅ Ȟ²(N; ℤ)` for the double covering `N`
branched along the knot, and `Ȟ²ⁿ⁺¹(W(S); ℤ) ≅ ℤ`. -/
theorem gramSpace_cohomology_of_odd (ho : Odd n) :
    (∀ i, i ≠ 0 → i ≠ n + 1 → i ≠ 2 * n + 1 →
      Subsingleton (cohomology PUnit.{1} (GramSpace hn S) ∅ intCoeff.{0} i)) ∧
    Nonempty (cohomology PUnit.{1} (GramSpace hn S) ∅ intCoeff.{0} (n + 1) ≃ₗ[ℤ]
      cohomology PUnit.{1} (ParallelPairs (GramSpace.offDiag S B) ℝ) ∅ intCoeff.{0} 2) ∧
    Nonempty (cohomology PUnit.{1} (GramSpace hn S) ∅ intCoeff.{0} (2 * n + 1) ≃ₗ[ℤ] ℤ) := by
  obtain ⟨m, hnm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : m ≠ 0 := by omega
  have he : Even m := by
    rw [hnm, Nat.odd_add_one, Nat.not_odd_iff_even] at ho
    exact ho
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isCompact
  have : CompactSpace (Subtype.val ⁻¹' B : Set φ.Compl) :=
    isCompact_iff_compactSpace.1 (hB.preimage continuous_subtype_val).isCompact
  -- the branched double covering
  let N := ParallelPairs (GramSpace.offDiag S B) ℝ
  have hV : IsOpenCell 3 φ.rootsCell := φ.isOpenCell_roots hn h
  have hQ : IsClosed (ParallelPairs.zeros (GramSpace.offDiag S B) ℝ ∩ (φ.rootsCell)ᶜ) :=
    (ParallelPairs.isClosed_zeros _ _).inter hV.isOpen.isClosed_compl
  have hy : KnotChart.rootsPoint hAB h hx ∈
      ParallelPairs.zeros (GramSpace.offDiag S B) ℝ ∩ (φ.rootsCell)ᶜ :=
    ⟨KnotChart.rootsPoint_mem hAB h hx, hxj⟩
  have hQ₂ := φ.isAcyclicPair_rootsPoint hAB h hx hxj hA₂
  have hQZ := φ.isAcyclicPair_rootsPoint hAB h hx hxj hAZ
  have h₂ := (ParallelPairs.isAcyclicPair_real
    (φ.isAcyclicPair_boundary_zeros hAB h hx hxj hB₂ hA₂)).of_homeomorph φ.rootsHomeomorph
      φ.rootsHomeomorph_preimage
  have hvan (i : ℕ) (hi : i ≠ 2) :=
    subsingleton_cohomology_of_mod_two hN hV hQ inter_subset_right hy hQ₂ hQZ h₂ hi
  obtain ⟨eN⟩ := nonempty_cohomology_two_equiv hV hQ inter_subset_right hy hQZ h₂
  -- the complement of the linear disk
  obtain ⟨hK₀, hK⟩ := φ.exists_equiv_pairs hn hB hAB h hx hxj hBZ hAZ hBc hm he hnm
  have hU := φ.isOpenCell_total hn h
  have hUc := hU.isOpen.isClosed_compl
  have hKv (i : ℕ) (hi : i ≠ 0) (hi' : i ≠ m + 2) : Subsingleton (cohomology PUnit.{1}
      ↥(Pullback.fst _ ⁻¹' range φ.j : Set (GramSpace hn S))ᶜ ∅ intCoeff.{0} i) := by
    by_cases him : i < m
    · exact hK₀ i hi him
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 him)
      have := hvan j (by omega)
      exact (hK j).some.symm.toEquiv.subsingleton
  have hcell (i : ℕ) (hi : i ≠ 2 * n + 1) := subsingleton_cohomology_cell intCoeff.{0} hU hi
  refine ⟨fun i hi₀ hi₁ hi₂ => ?_, ?_, ?_⟩
  · have := hKv i hi₀ (by omega)
    have := hcell i hi₂
    refine subsingleton_of_forall_eq 0 fun z => ?_
    obtain ⟨y, rfl⟩ := (exact_closedPair₁ _ intCoeff.{0} i hUc z).1 (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, map_zero]
  · obtain ⟨e⟩ := hK 2
    have h₀ := hcell (n + 1) (by omega)
    have h₁ := hcell (n + 1 + 1) (by omega)
    have e' : cohomology PUnit.{1} (GramSpace hn S) ∅ intCoeff.{0} (n + 1) ≃ₗ[ℤ]
        cohomology PUnit.{1} ↥(Pullback.fst _ ⁻¹' range φ.j : Set (GramSpace hn S))ᶜ ∅
          intCoeff.{0} (n + 1) := restrictEquivOfSubsingleton (empty_subset _) hUc _ h₀ h₁
    rw [show 2 + m = n + 1 by omega] at e
    exact ⟨(e'.trans e.symm).trans eN⟩
  · have h₀ := hKv (2 * n) (by omega) (by omega)
    have h₁ := hKv (2 * n + 1) (by omega) (by omega)
    refine ⟨(LinearEquiv.ofBijective (cohomologyMapOfSubset PUnit.{1} .rel
      (empty_subset (Pullback.fst _ ⁻¹' range φ.j : Set (GramSpace hn S))ᶜ) intCoeff.{0}
        (2 * n + 1)).hom ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun z => ?_⟩).symm.trans
          ((cellCohomologyEquiv intCoeff.{0} hU).trans ULift.moduleEquiv)⟩
    · obtain ⟨y, rfl⟩ := (exact_closedPair₃ _ intCoeff.{0} (2 * n) hUc z).1 hz
      rw [Subsingleton.elim y 0, map_zero]
    · exact (exact_closedPair₁ _ intCoeff.{0} (2 * n + 1) hUc z).1 (Subsingleton.elim _ _)

end Odd

end TopComb
