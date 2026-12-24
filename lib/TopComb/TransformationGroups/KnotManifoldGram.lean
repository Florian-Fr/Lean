module

public import TopComb.TransformationGroups.KnotManifoldCells
public import TopComb.TransformationGroups.KnotSpaceSimplyConnected

/-!
# The strata of the space of a family of Gram matrices

Let `n ≥ 2` and let `S = (r, w) : Y → C` be a family of Gram matrices over a compact Hausdorff space
`Y`, where `|w| = r` holds exactly on the closed set `P`. The `O(n)`-space `W(S)` of Section V.10 of
G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), consists of
the `(y, u, v)`, `u, v ∈ ℝⁿ`, such that `(u, v)` has the Gram matrix `S(y)`.

* `TopComb.GramSpace.frameMap`: the map `(F, y) ↦ (y, F √S(y))` from the product of `Y` with the
  space of orthonormal pairs `F` onto `W(S)`. It is a relative homeomorphism onto the pair of `W(S)`
  and its part over `P`, so this pair is acyclic if `(Y, P)` is
  (`TopComb.GramSpace.isAcyclicPair_boundary`).
* `TopComb.GramSpace.boundaryHomeomorph`: the part of `W(S)` over `P` is the space `P(w, ℝⁿ)` of
  pairs of parallel vectors.
* `TopComb.GramSpace.isAcyclicPair_zeros`: if `(Y, P)` is acyclic and the pair of `P(w, ℝⁿ)` and its
  part over the zeros of `r` is, so is the pair of `W(S)` and its part over the zeros of `r`.
* `TopComb.GramSpace.isAcyclicPair_point`: the pair `(W(S), p)` for a point `p` over a zero of `r`.
-/

@[expose] public section

noncomputable section

open Set Function Topology MulAction Matrix TopComb.Cech

namespace TopComb

universe v

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

/-- **Orthonormal pairs of vectors of `ℝⁿ`**, as the pairs with Gram matrix `(2, 0)`. -/
def Frames (n : ℕ) : Type := {F : FramePair n // pairGram F = (2, 0)}

instance (n : ℕ) : TopologicalSpace (Frames n) := inferInstanceAs (TopologicalSpace (Subtype _))

instance (n : ℕ) : T2Space (Frames n) := inferInstanceAs (T2Space (Subtype _))

section Frames

variable {n : ℕ} (hn : 2 ≤ n)

/-- The orbit map `g ↦ g (e₀, e₁)` onto the orthonormal pairs. -/
def frameOrbit (g : orthogonalGroup (Fin n) ℝ) : Frames n :=
  ⟨g • basePair hn, by rw [pairGram_smul, pairGram_basePair]⟩

theorem continuous_frameOrbit : Continuous (frameOrbit hn) :=
  Continuous.subtype_mk (continuous_id.smul continuous_const) _

theorem surjective_frameOrbit : Surjective (frameOrbit hn) := fun F => by
  obtain ⟨g, hg⟩ := exists_smul_eq_of_pairGram_eq ((pairGram_basePair hn).trans F.2.symm)
  exact ⟨g, Subtype.ext hg⟩

include hn in
theorem compactSpace_frames : CompactSpace (Frames n) :=
  (surjective_frameOrbit hn).compactSpace (continuous_frameOrbit hn)

end Frames

namespace GramSpace

variable {n : ℕ} {hn : 2 ≤ n} {Y : Type} [TopologicalSpace Y] {S : C(Y, gramCone)}

theorem continuous_smul_sect :
    Continuous fun p : orthogonalGroup (Fin n) ℝ × Y => p.1 • sect hn S p.2 := by fun_prop

theorem surjective_smul_sect :
    Surjective fun p : orthogonalGroup (Fin n) ℝ × Y => p.1 • sect hn S p.2 := fun p => by
  obtain ⟨g, hg⟩ := exists_smul_sect hn S p
  exact ⟨(g, _), hg⟩

instance [CompactSpace Y] : CompactSpace (GramSpace hn S) :=
  surjective_smul_sect.compactSpace continuous_smul_sect

/-! ### The part over the points with `|w| < r` -/

variable (hn S) in
/-- **The map `(F, y) ↦ (y, F √S(y))`** from orthonormal pairs `F` to `W(S)`. -/
def frameMap (x : Frames n × Y) : GramSpace hn S :=
  mk x.2 (frameRight (rootA (S x.2)) (rootB (S x.2)) x.1.1) (by
    obtain ⟨g, hg⟩ := surjective_frameOrbit hn x.1
    rw [← congrArg Subtype.val hg]
    change pairGram (frameRight _ _ (g • basePair hn)) = _
    rw [frameRight_smul, pairGram_smul]
    exact pairGram_gramSection hn (S x.2).2)

theorem frameMap_frameOrbit (g : orthogonalGroup (Fin n) ℝ) (y : Y) :
    frameMap hn S (frameOrbit hn g, y) = g • sect hn S y :=
  Pullback.ext rfl (frameRight_smul _ _ _ _)

theorem surjective_frameMap : Surjective (frameMap hn S) := fun p => by
  obtain ⟨⟨g, y⟩, hg⟩ := surjective_smul_sect p
  exact ⟨(frameOrbit hn g, y), (frameMap_frameOrbit g y).trans hg⟩

variable [CompactSpace Y] [T2Space Y]

theorem continuous_frameMap : Continuous (frameMap hn S) := by
  have := compactSpace_frames hn
  have hq : IsQuotientMap fun p : orthogonalGroup (Fin n) ℝ × Y => (frameOrbit hn p.1, p.2) :=
    IsClosedMap.isQuotientMap (Continuous.isClosedMap (by
      exact ((continuous_frameOrbit hn).comp continuous_fst).prodMk continuous_snd))
      (((continuous_frameOrbit hn).comp continuous_fst).prodMk continuous_snd)
      ((surjective_frameOrbit hn).prodMap surjective_id)
  refine hq.continuous_iff.2 ?_
  convert continuous_smul_sect (hn := hn) (S := S) using 1
  exact funext fun p => frameMap_frameOrbit p.1 p.2

variable {P : Set Y}

omit [CompactSpace Y] [T2Space Y] in
/-- **The map `(F, y) ↦ (y, F √S(y))` is injective over the points with `|w| < r`.** -/
theorem injOn_frameMap (hint : ∀ y ∉ P, ‖(S y).1.2‖ < (S y).1.1) :
    InjOn (frameMap hn S) (univ ×ˢ P)ᶜ := by
  rintro ⟨F, y⟩ hF ⟨F', y'⟩ - h
  have hy : y ∉ P := fun hy => hF ⟨trivial, hy⟩
  obtain rfl : y = y' := congrArg (Pullback.fst _) h
  have h₂ : frameRight (rootA (S y)) (rootB (S y)) F.1 =
      frameRight (rootA (S y)) (rootB (S y)) F'.1 := congrArg (Pullback.snd _) h
  have hr : 0 < (S y).1.1 := (norm_nonneg _).trans_lt (hint y hy)
  have hne : Complex.normSq (rootA (S y)) ≠ Complex.normSq (rootB (S y)) := by
    have h₃ := four_mul_rootA_sq (S y).2
    have h₄ := four_mul_normSq_rootB (S y).2 hr
    have h₅ : 0 < Real.sqrt ((S y).1.1 ^ 2 - ‖(S y).1.2‖ ^ 2) :=
      Real.sqrt_pos.2 (sub_pos.2 (pow_lt_pow_left₀ (hint y hy) (norm_nonneg _) two_ne_zero))
    rw [Complex.normSq_ofReal, ← pow_two]
    intro h
    rw [← h] at h₄
    linarith
  have h₃ : F.1 = F'.1 := (frameRight_inverse hne F.1).symm.trans
    ((congrArg (frameRight _ _) h₂).trans (frameRight_inverse hne F'.1))
  exact Prod.ext (Subtype.ext h₃) rfl

variable {R : Type v} [CommRing R] {M : ModuleCat.{v} R}

/-- **The part of `W(S)` over the points with `|w| < r`**: the pair of `W(S)` and its part over `P`
is acyclic if `(Y, P)` is. -/
theorem isAcyclicPair_boundary (hint : ∀ y ∉ P, ‖(S y).1.2‖ < (S y).1.1)
    (hY : IsAcyclicPair M Y P) :
    IsAcyclicPair M (GramSpace hn S) (Pullback.fst _ ⁻¹' P) := by
  have := compactSpace_frames hn
  exact (hY.prod (F := Frames n)).of_relHomeomorph continuous_frameMap surjective_frameMap
    (by rw [univ_prod]; rfl) (injOn_frameMap hint)

/-! ### The part over the points with `|w| = r` -/

variable (S P) in
/-- The function `w` on `P`. -/
def offDiag : C(P, ℂ) := ⟨fun y => (S y).1.2, by fun_prop⟩

omit [CompactSpace Y] [T2Space Y] in
/-- **The part of `W(S)` over the points with `|w| = r`** consists of pairs of parallel vectors. -/
def boundaryHomeomorph (hbd : ∀ y ∈ P, ‖(S y).1.2‖ = (S y).1.1) :
    (Pullback.fst _ ⁻¹' P : Set (GramSpace hn S)) ≃ₜ
      ParallelPairs (offDiag S P) (EuclideanSpace ℝ (Fin n)) where
  toFun p := ⟨(⟨Pullback.fst _ p.1, p.2⟩, Pullback.snd _ p.1), by
    have h := pairGram_snd p.1
    refine ⟨(congrArg Prod.fst h).trans (hbd _ p.2).symm, congrArg (fun q => (q.2 : ℂ).re) h, ?_⟩
    rw [norm_add_sq_real, add_sub_right_comm, add_sub_cancel_right, add_sub_cancel_left]
    exact congrArg (fun q => (q.2 : ℂ).im) h⟩
  invFun q := ⟨mk q.1.1 q.1.2 (by
    obtain ⟨h₁, h₂, h₃⟩ := q.2
    refine Prod.ext (h₁.trans (hbd _ q.1.1.2)) (Complex.ext h₂ ?_)
    rw [norm_add_sq_real, add_sub_right_comm, add_sub_cancel_right, add_sub_cancel_left] at h₃
    exact h₃), q.1.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_) _
    · exact (Pullback.fst _).continuous.comp continuous_subtype_val
    · exact (Pullback.snd _).continuous.comp continuous_subtype_val
  continuous_invFun := by
    have hv : Continuous (Subtype.val :
        ParallelPairs (offDiag S P) (EuclideanSpace ℝ (Fin n)) → _) := continuous_subtype_val
    exact Continuous.subtype_mk (continuous_mk
      (continuous_subtype_val.comp (continuous_fst.comp hv)) (continuous_snd.comp hv) _) _

omit [CompactSpace Y] [T2Space Y] in
theorem zeros_subset (hint : ∀ y ∉ P, ‖(S y).1.2‖ < (S y).1.1) :
    ({p | (S (Pullback.fst _ p)).1.1 = 0} : Set (GramSpace hn S)) ⊆ Pullback.fst _ ⁻¹' P :=
  fun p hp => by
    by_contra h
    have := hint _ h
    rw [show (S (Pullback.fst _ p)).1.1 = 0 from hp] at this
    exact this.not_ge (norm_nonneg _)

omit [CompactSpace Y] [T2Space Y] in
theorem boundaryHomeomorph_preimage_zeros (hbd : ∀ y ∈ P, ‖(S y).1.2‖ = (S y).1.1) :
    boundaryHomeomorph (hn := hn) hbd ⁻¹'
      ParallelPairs.zeros (offDiag S P) (EuclideanSpace ℝ (Fin n)) =
        Subtype.val ⁻¹' {p | (S (Pullback.fst _ p)).1.1 = 0} := by
  ext p
  exact norm_eq_zero.symm.trans (Eq.congr_left (hbd _ p.2))

/-- **The pair of `W(S)` and its part over the zeros of `r`** has the cohomology of the pair of the
pairs of parallel vectors over `P`, if `(Y, P)` is acyclic. -/
theorem nonempty_zerosEquiv (hP : IsClosed P) (hbd : ∀ y ∈ P, ‖(S y).1.2‖ = (S y).1.1)
    (hint : ∀ y ∉ P, ‖(S y).1.2‖ < (S y).1.1) (hY : IsAcyclicPair M Y P) (i : ℕ) :
    Nonempty (cohomology PUnit.{1} (ParallelPairs (offDiag S P) (EuclideanSpace ℝ (Fin n)))
      (ParallelPairs.zeros _ _) M i ≃ₗ[R]
        cohomology PUnit.{1} (GramSpace hn S) {p | (S (Pullback.fst _ p)).1.1 = 0} M i) := by
  have h := isAcyclicPair_boundary (hn := hn) hint hY
  exact ⟨(cohomologyIsoOfHomeomorph .rel M i (boundaryHomeomorph (hn := hn) hbd)
    (boundaryHomeomorph_preimage_zeros hbd)).toLinearEquiv.trans
      (restrictEquivOfSubsingleton (zeros_subset hint) (hP.preimage (Pullback.fst _).continuous) i
        (h i) (h (i + 1))).symm⟩

/-- **The pair of `W(S)` and its part over the zeros of `r`** is acyclic if `(Y, P)` is and if the
pair of the pairs of parallel vectors over `P` is. -/
theorem isAcyclicPair_zeros (hP : IsClosed P) (hbd : ∀ y ∈ P, ‖(S y).1.2‖ = (S y).1.1)
    (hint : ∀ y ∉ P, ‖(S y).1.2‖ < (S y).1.1) (hY : IsAcyclicPair M Y P)
    (hE : IsAcyclicPair M _
      (ParallelPairs.zeros (offDiag S P) (EuclideanSpace ℝ (Fin n)))) :
    IsAcyclicPair M (GramSpace hn S) {p | (S (Pullback.fst _ p)).1.1 = 0} := fun i =>
  have := hE i
  (nonempty_zerosEquiv (hn := hn) hP hbd hint hY i).some.symm.toEquiv.subsingleton

omit [CompactSpace Y] in
/-- The part of `W(S)` over the zeros of `r` is the set of zeros. -/
def zerosHomeomorph :
    ({y | (S y).1.1 = 0} : Set Y) ≃ₜ
      ({p | (S (Pullback.fst _ p)).1.1 = 0} : Set (GramSpace hn S)) where
  toFun y := ⟨mk y.1 0 (by
    rw [pairGram_zero]
    refine Prod.ext y.2.symm (norm_le_zero_iff.1 ?_).symm
    exact (S y.1).2.trans y.2.le), y.2⟩
  invFun p := ⟨Pullback.fst _ p.1, p.2⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext (Pullback.ext rfl (by
    have h : ‖(Pullback.snd _ p.1).1‖ ^ 2 + ‖(Pullback.snd _ p.1).2‖ ^ 2 = 0 :=
      (congrArg Prod.fst (pairGram_snd p.1)).trans p.2
    refine Prod.ext ?_ ?_ <;> refine (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ?_)).symm <;>
      linarith [sq_nonneg ‖(Pullback.snd _ p.1).1‖, sq_nonneg ‖(Pullback.snd _ p.1).2‖]))
  continuous_toFun := by
    exact Continuous.subtype_mk (continuous_mk continuous_subtype_val continuous_const _) _
  continuous_invFun := by
    exact Continuous.subtype_mk
      ((Pullback.fst _).continuous.comp continuous_subtype_val) _

omit [CompactSpace Y] [T2Space Y] in
/-- The zeros of `r` in `W(S)` and one of them form an acyclic pair if they do so in `Y`. -/
theorem isAcyclicPair_zeros_singleton {p : GramSpace hn S} (hp : (S (Pullback.fst _ p)).1.1 = 0)
    (hQ : IsAcyclicPair M ({y | (S y).1.1 = 0} : Set Y) (Subtype.val ⁻¹' {Pullback.fst _ p})) :
    IsAcyclicPair M ({p | (S (Pullback.fst _ p)).1.1 = 0} : Set (GramSpace hn S))
      (Subtype.val ⁻¹' {p}) := by
  refine hQ.of_homeomorph zerosHomeomorph ?_
  ext y
  refine ⟨fun hy => congrArg (Pullback.fst _) hy, fun hy => ?_⟩
  have : y = zerosHomeomorph.symm ⟨p, hp⟩ := Subtype.ext hy
  rw [this]
  exact congrArg Subtype.val (zerosHomeomorph.apply_symm_apply ⟨p, hp⟩)

omit [CompactSpace Y] in
/-- **`(W(S), p)` is acyclic** for a point `p` over a zero of `r` if in addition the pair of the
zeros of `r` and this point is. -/
theorem isAcyclicPair_point {p : GramSpace hn S} (hp : (S (Pullback.fst _ p)).1.1 = 0)
    (h : IsAcyclicPair M (GramSpace hn S) {p | (S (Pullback.fst _ p)).1.1 = 0})
    (hQ : IsAcyclicPair M ({y | (S y).1.1 = 0} : Set Y) (Subtype.val ⁻¹' {Pullback.fst _ p})) :
    IsAcyclicPair M (GramSpace hn S) {p} := by
  refine h.trans (singleton_subset_iff.2 hp) ?_ (isAcyclicPair_zeros_singleton hp hQ)
  exact isClosed_eq (by fun_prop) continuous_const

end GramSpace

end TopComb
