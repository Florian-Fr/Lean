module

public import TopComb.FaceRing.Hochster
public import TopComb.MomentAngleRing.JoinProducts
public import TopComb.MomentAngleTor.Grading
public import TopComb.PolyhedralProducts.CardCohomology

/-!
# The parts of the cohomology ring and their products

The part of the cohomology ring of the moment-angle complex `Z_K` for a set `J` is the reduced
simplicial cohomology of the full subcomplex `K_J`, and the product of the parts for two disjoint
sets `I` and `J` is given by an explicit formula for simplicial cochains: with a sign that depends
only on `I`, `J` and the degree, it is the restriction to `K_{I ∪ J}` of the product cochain on the
join of `K_I` and `K_J`.

## Main definitions and statements

* `TopComb.MomentAngleTor.strandCochain J j φ`: the element of the Koszul algebra for a cochain.
* `TopComb.MomentAngleTor.strandClass K J j`: the map from the simplicial cocycles of `K_J` to the
  cohomology ring of `Z_K`; its kernel (`strandClass_eq_zero_iff`) and its image
  (`range_strandClass`).
* `TopComb.MomentAngleTor.joinCochain I J p q φ ψ`: the product cochain.
* `TopComb.MomentAngleTor.strandClass_mul`: **the products**, with the sign.
* `TopComb.MomentAngleTor.strandClass_mul_of_not_disjoint`: the products for intersecting sets.

## References

* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368, Chapters 3 and 4.
* I. V. Baskakov, V. M. Buchstaber, T. E. Panov, *Algebras of cellular cochains, and torus actions*,
  2004.
-/

@[expose] public section

noncomputable section

open Finset TopComb.FaceRing TopComb.SetChain TopComb.PolyhedralProducts
  TopComb.MomentAngleRing PreAbstractSimplicialComplex

namespace TopComb.MomentAngleTor

/-! ### Signs -/

section Signs

variable {ι : Type*} [LinearOrder ι] (R : Type*) [CommRing R]

theorem swapSign_mul_swapSign_comm {A B : Finset ι} (h : Disjoint A B) :
    swapSign R A B * swapSign R B A = (-1) ^ (#B * #A) := by
  have h₁ (A B : Finset ι) : swapSign R A B =
      ∏ i ∈ A, ∏ j ∈ B, if j < i then (-1 : R) else 1 := by
    refine prod_congr rfl fun i _ => ?_
    rw [low, prod_ite, prod_const, prod_const, one_pow, mul_one]
  rw [h₁ A B, h₁ B A, prod_comm (s := B), ← prod_mul_distrib, pow_mul, ← prod_const, ← prod_const]
  refine prod_congr rfl fun i hi => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j hj => ?_
  rcases lt_trichotomy i j with h' | h' | h'
  · rw [ite_eq_right h'.asymm, ite_eq_left h', one_mul]
  · exact absurd (h' ▸ hj) (Finset.disjoint_left.mp h hi)
  · rw [ite_eq_left h', ite_eq_right h'.asymm, mul_one]

variable {R}

/-- With the signs `swapSign ρ J` the differential of the strand of `J` is the simplicial
coboundary. -/
theorem strandDiff_swapSign_mul {J ρ : Finset ι} (hρ : ρ ⊆ J) (φ : Finset ι → R) :
    strandDiff R J (fun σ => swapSign R σ J * φ σ) ρ =
      swapSign R ρ J * pair R φ (bdFace R ρ) := by
  rw [strandDiff, pair_bdFace, Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h₁ : swapSign R ρ J = low R i J * swapSign R (ρ.erase i) J := by
    rw [← swapSign_insert R (notMem_erase i ρ), insert_erase hi]
  have h₂ : low R i J = low R i (J \ ρ) * low R i ρ := by
    rw [← low_union R i sdiff_disjoint, sdiff_union_of_subset hρ]
  have h₃ : sgn R ρ i = low R i ρ := rfl
  rw [h₁, h₂, h₃]
  linear_combination -(low R i (J \ ρ) * swapSign R (ρ.erase i) J * φ (ρ.erase i)) *
    low_mul_self R i ρ

end Signs

/-! ### The elements of the finite model for simplicial cochains -/

section Cochains

variable {ι : Type} [LinearOrder ι] {R : Type} [CommRing R]

variable (R) in
/-- The element of the finite model for a function `φ` on the finite sets: the sum of the products
`± φ ρ • u (J ∖ ρ) * v ρ` over the subsets `ρ` of `J` with `j` elements. -/
def strandCochain (J : Finset ι) (j : ℕ) : (Finset ι → R) →ₗ[R] KoszulModel ι R where
  toFun φ α ρ := if α = J \ ρ ∧ ρ ⊆ J ∧ #ρ = j then swapSign R ρ J * φ ρ else 0
  map_add' φ ψ := KoszulModel.ext fun α ρ => by
    change _ = (if _ then _ else (0 : R)) + if _ then _ else (0 : R)
    split_ifs
    · exact mul_add _ _ _
    · exact (add_zero _).symm
  map_smul' r φ := KoszulModel.ext fun α ρ => by
    change _ = r * if _ then _ else (0 : R)
    split_ifs
    · exact mul_left_comm _ _ _
    · exact (mul_zero _).symm

variable {J : Finset ι} {j : ℕ} {φ : Finset ι → R}

theorem strandCochain_apply (α ρ : Finset ι) : strandCochain R J j φ α ρ =
    if α = J \ ρ ∧ ρ ⊆ J ∧ #ρ = j then swapSign R ρ J * φ ρ else 0 := rfl

theorem inStrand_strandCochain : InStrand J (strandCochain R J j φ) := fun α ρ h => by
  rw [strandCochain_apply]
  refine ite_eq_right fun h' => h ?_
  rw [h'.1, sdiff_union_of_subset h'.2.1]

theorem strand_strandCochain {ρ : Finset ι} (h : ρ ⊆ J) : strand (strandCochain R J j φ) J ρ =
    if #ρ = j then swapSign R ρ J * φ ρ else 0 := by
  rw [strand, strandCochain_apply]
  exact if_congr ⟨fun h => h.2.2, fun h' => ⟨rfl, h, h'⟩⟩ rfl rfl

variable [Fintype ι]

/-- The differential preserves the strands. -/
theorem InStrand.modelD_apply_eq_zero {I : Finset ι} {a : KoszulModel ι R} (h : InStrand I a)
    {α ρ : Finset ι} (hd : Disjoint α ρ) (hI : α ∪ ρ ≠ I) : modelD a α ρ = 0 := by
  rw [modelD_apply _ hd]
  refine sum_eq_zero fun i hi => ?_
  rw [h _ _ fun h' => hI ?_, mul_zero]
  rw [← h', insert_union, ← union_insert, insert_erase hi]

theorem modelD_strandCochain {ρ : Finset ι} (h : ρ ⊆ J) :
    modelD (strandCochain R J j φ) (J \ ρ) ρ =
      if #ρ = j + 1 then swapSign R ρ J * pair R φ (bdFace R ρ) else 0 := by
  have h₁ := modelD_strand (strandCochain R J j φ) h
  rw [strand] at h₁
  rw [h₁]
  split_ifs with hj
  · rw [← strandDiff_swapSign_mul h]
    refine sum_congr rfl fun i hi => ?_
    rw [strand_strandCochain ((erase_subset i ρ).trans h), ite_eq_left]
    rw [card_erase_of_mem hi, hj, Nat.add_sub_cancel]
  · refine sum_eq_zero fun i hi => ?_
    rw [strand_strandCochain ((erase_subset i ρ).trans h), ite_eq_right, mul_zero]
    rw [card_erase_of_mem hi]
    have := card_pos.mpr ⟨i, hi⟩
    omega

omit [Fintype ι] in
theorem eq_sdiff_of_disjoint {α ρ J : Finset ι} (hd : Disjoint α ρ) (h : α ∪ ρ = J) :
    α = J \ ρ ∧ ρ ⊆ J := by
  subst h
  exact ⟨(union_sdiff_cancel_right hd).symm, subset_union_right⟩

variable {K : PreAbstractSimplicialComplex ι}

/-- **The strands are the augmented cochain complexes of the full subcomplexes**: the element for
`φ` is a cocycle modulo the ideal of `K` if and only if `φ` is a cocycle of `K_J`. -/
theorem strandCochain_mem_modelCocycles_iff : strandCochain R J j φ ∈ modelCocycles R K ↔
    φ ∈ cocyclesOfCard R (restrictFaces K J) j := by
  rw [mem_modelCocycles, mem_cocyclesOfCard]
  constructor
  · rintro h ρ ⟨⟨hρ, hJ⟩, hj⟩
    have h₁ := h (J \ ρ) ρ hρ sdiff_disjoint
    rw [modelD_strandCochain hJ, ite_eq_left hj] at h₁
    have h₂ := congrArg (swapSign R ρ J * ·) h₁
    simpa only [← mul_assoc, swapSign_mul_self, one_mul, mul_zero] using h₂
  · intro h α ρ hρ hd
    by_cases hJ : α ∪ ρ = J
    · obtain ⟨rfl, hρJ⟩ := eq_sdiff_of_disjoint hd hJ
      rw [modelD_strandCochain hρJ]
      split_ifs with hj
      · rw [h ρ ⟨⟨hρ, hρJ⟩, hj⟩, mul_zero]
      · rfl
    · exact inStrand_strandCochain.modelD_apply_eq_zero hd hJ

/-- **The strands are the augmented cochain complexes of the full subcomplexes**: the element for
`φ` is a coboundary modulo the ideal of `K` if and only if `φ` is a coboundary of `K_J`. -/
theorem exists_modelD_sub_strandCochain_mem_iff :
    (∃ y, modelD y - strandCochain R J j φ ∈ modelIdeal R (augFaces K)) ↔
      φ ∈ coboundariesOfCard R (restrictFaces K J) j := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun σ => swapSign R σ J * strand y J σ, ?_⟩
    rintro ρ ⟨⟨hρ, hJ⟩, hj⟩
    have h₁ : strand (modelD y) J ρ - strand (strandCochain R J j φ) J ρ = 0 :=
      hy (J \ ρ) ρ hρ sdiff_disjoint
    rw [modelD_strand y hJ, strand_strandCochain hJ, ite_eq_left hj, sub_eq_zero] at h₁
    have h₂ : (fun σ => swapSign R σ J * (swapSign R σ J * strand y J σ)) = strand y J := by
      funext σ
      rw [← mul_assoc, swapSign_mul_self, one_mul]
    rw [← h₂, strandDiff_swapSign_mul hJ] at h₁
    have h₃ := congrArg (swapSign R ρ J * ·) h₁
    simpa only [← mul_assoc, swapSign_mul_self, one_mul] using h₃.symm
  · rintro ⟨ψ, hψ⟩
    cases j with
    | zero =>
      refine ⟨0, fun α ρ hρ hd => ?_⟩
      have h₁ : strandCochain R J 0 φ α ρ = 0 := by
        rw [strandCochain_apply]
        refine ite_eq_right_iff.mpr fun h => ?_
        rw [hψ ρ ⟨⟨hρ, h.2.1⟩, h.2.2⟩, card_eq_zero.mp h.2.2, pair_bdFace, sum_empty, mul_zero]
      rw [map_zero, zero_sub]
      exact (congrArg Neg.neg h₁).trans neg_zero
    | succ j =>
      refine ⟨strandCochain R J j ψ, fun α ρ hρ hd => ?_⟩
      change modelD (strandCochain R J j ψ) α ρ - strandCochain R J (j + 1) φ α ρ = 0
      by_cases hJ : α ∪ ρ = J
      · obtain ⟨rfl, hρJ⟩ := eq_sdiff_of_disjoint hd hJ
        have h₁ := strand_strandCochain (j := j + 1) (φ := φ) hρJ
        rw [strand] at h₁
        rw [modelD_strandCochain hρJ, h₁]
        split_ifs with hj
        · rw [hψ ρ ⟨⟨hρ, hρJ⟩, hj⟩, sub_self]
        · exact sub_self 0
      · rw [inStrand_strandCochain.modelD_apply_eq_zero hd hJ, inStrand_strandCochain _ _ hJ,
          sub_self]

/-! ### The classes -/

variable (R K) in
/-- **The part of the cohomology ring for a set `J`**: the map from the reduced simplicial cocycles
of the full subcomplex `K_J` on the faces with `j` vertices, that is, in the degree `j - 1`, to the
cohomology ring of the moment-angle complex. Its image is the part for `J` in the degree
`j + |J|`, see `TopComb.MomentAngleTor.range_strandClass`. -/
def strandClass (J : Finset ι) (j : ℕ) : cocyclesOfCard R (restrictFaces K J) j →ₗ[R]
    CohomologyRing R (TopCat.of (momentAngleComplex K)) :=
  (complementRestrictEquiv R K).toLinearMap ∘ₗ modelClass R K ∘ₗ
    ((strandCochain R J j).restrict fun _ hφ => strandCochain_mem_modelCocycles_iff.mpr hφ)

theorem strandClass_apply (φ : cocyclesOfCard R (restrictFaces K J) j) : strandClass R K J j φ =
    complementRestrictEquiv R K (modelClass R K ⟨strandCochain R J j φ.1,
      strandCochain_mem_modelCocycles_iff.mpr φ.2⟩) := rfl

/-- The kernel consists of the simplicial coboundaries. -/
theorem strandClass_eq_zero_iff (φ : cocyclesOfCard R (restrictFaces K J) j) :
    strandClass R K J j φ = 0 ↔ φ.1 ∈ coboundariesOfCard R (restrictFaces K J) j := by
  rw [strandClass_apply, EmbeddingLike.map_eq_zero_iff, modelClass_eq_zero_iff]
  exact exists_modelD_sub_strandCochain_mem_iff

theorem strandClass_mem (φ : cocyclesOfCard R (restrictFaces K J) j) :
    strandClass R K J j φ ∈ cohomologyPart R (resetClosed_momentAngleComplex K) J ⊓
      LinearMap.range (cohomologyOf (K := R) (X := TopCat.of (momentAngleComplex K)) (j + #J)) := by
  constructor
  · exact ringPull_mem_cohomologyPart (complementHomotopyEquiv K fun _ : ι => ℂ).toFun
      (fun _ => rfl) (modelClass_mem_cohomologyPart _ inStrand_strandCochain)
  · obtain ⟨y, hy⟩ := modelClass_mem_range (n := j + #J)
      ⟨strandCochain R J j φ.1, strandCochain_mem_modelCocycles_iff.mpr φ.2⟩ fun α ρ h => by
        change (if _ then _ else (0 : R)) ≠ 0 at h
        have h₁ := (ite_ne_right_iff.mp h).1
        rw [h₁.1, card_sdiff_of_subset h₁.2.1, h₁.2.2]
        have := card_le_card h₁.2.1
        omega
    rw [strandClass_apply, ← hy]
    exact ⟨_, (ringPull_cohomologyOf R (complementHomotopyEquiv K fun _ : ι => ℂ).toFun _ y).symm⟩

/-- Every class is a sum of the classes of simplicial cocycles of full subcomplexes. -/
theorem exists_sum_strandClass (c : CohomologyRing R (TopCat.of (momentAngleComplex K))) :
    ∃ φ : ∀ (J : Finset ι) (j : ℕ), cocyclesOfCard R (restrictFaces K J) j,
      ∑ J, ∑ j ∈ range (Fintype.card ι + 1), strandClass R K J j (φ J j) = c := by
  obtain ⟨c, rfl⟩ := (complementRestrictEquiv R K).surjective c
  obtain ⟨a, rfl⟩ := exists_modelClass_eq c
  have hφ (J : Finset ι) (j : ℕ) : (fun σ => swapSign R σ J * strand a.1 J σ) ∈
      cocyclesOfCard R (restrictFaces K J) j := by
    refine mem_cocyclesOfCard.mpr ?_
    rintro ρ ⟨⟨hρ, hJ⟩, -⟩
    have h₁ : strand (modelD a.1) J ρ = 0 := a.2 (J \ ρ) ρ hρ sdiff_disjoint
    have h₂ : (fun σ => swapSign R σ J * (swapSign R σ J * strand a.1 J σ)) = strand a.1 J := by
      funext σ
      rw [← mul_assoc, swapSign_mul_self, one_mul]
    rw [modelD_strand _ hJ, ← h₂, strandDiff_swapSign_mul hJ] at h₁
    have h₃ := congrArg (swapSign R ρ J * ·) h₁
    simpa only [← mul_assoc, swapSign_mul_self, one_mul, mul_zero] using h₃
  refine ⟨fun J j => ⟨_, hφ J j⟩, ?_⟩
  simp only [strandClass_apply]
  simp only [← map_sum]
  refine congrArg (complementRestrictEquiv R K) (modelClass_congr (Ideal.Quotient.eq.mpr ?_))
  intro α ρ hρ hd
  have h₁ : (∑ J, ∑ j ∈ range (Fintype.card ι + 1),
      (⟨strandCochain R J j fun σ => swapSign R σ J * strand a.1 J σ,
        strandCochain_mem_modelCocycles_iff.mpr (hφ J j)⟩ : modelCocycles R K)).1 α ρ =
      ∑ J, ∑ j ∈ range (Fintype.card ι + 1),
        strandCochain R J j (fun σ => swapSign R σ J * strand a.1 J σ) α ρ := by
    let e : modelCocycles R K →ₗ[R] R :=
      { toFun := fun x => x.1 α ρ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine (map_sum e _ _).trans (sum_congr rfl fun J _ => ?_)
    exact map_sum e _ _
  refine (congrArg (· - a.1 α ρ) h₁).trans (sub_eq_zero.mpr ?_)
  obtain ⟨h₂, h₃⟩ := eq_sdiff_of_disjoint hd rfl
  rw [sum_eq_single (α ∪ ρ), sum_eq_single #ρ, strandCochain_apply, ite_eq_left ⟨h₂, h₃, rfl⟩,
    ← mul_assoc, swapSign_mul_self, one_mul, strand, ← h₂]
  · exact fun j _ hj => ite_eq_right fun h => hj h.2.2.symm
  · exact fun h => absurd (mem_range.mpr (Nat.lt_succ_of_le (card_le_univ ρ))) h
  · exact fun J _ hJ => sum_eq_zero fun j _ => inStrand_strandCochain _ _ hJ.symm
  · exact fun h => absurd (mem_univ _) h

/-- **The image** is the part for `J` in the degree `j + |J|`. -/
theorem range_strandClass (J : Finset ι) (j : ℕ) : LinearMap.range (strandClass R K J j) =
    cohomologyPart R (resetClosed_momentAngleComplex K) J ⊓
      LinearMap.range (cohomologyOf (K := R) (X := TopCat.of (momentAngleComplex K)) (j + #J)) := by
  refine le_antisymm (LinearMap.range_le_iff_comap.mpr (eq_top_iff.mpr fun φ _ =>
    strandClass_mem φ)) ?_
  rintro c ⟨hc, hcn⟩
  obtain ⟨φ, hφ⟩ := exists_sum_strandClass c
  have h₁ := (iSupIndep_iff_finsetSum_eq_imp_eq _).mp (isInternal_cohomologyPart (R := R)
    (resetClosed_momentAngleComplex K)).submodule_iSupIndep univ
      (fun I => ∑ j ∈ range (Fintype.card ι + 1), strandClass R K I j (φ I j))
      (fun I => if I = J then c else 0) (fun I _ => ⟨Submodule.sum_mem _ fun j _ =>
        (strandClass_mem (φ I j)).1, by
          split_ifs with h
          · exact h ▸ hc
          · exact Submodule.zero_mem _⟩)
      (by rw [hφ, sum_ite_eq', ite_eq_left (mem_univ J)]) J (mem_univ J)
  rw [ite_eq_left rfl] at h₁
  have h₂ := ((iSupIndep_range_cohomologyOf (R := R) (TopCat.of (momentAngleComplex K))).comp
    (f := fun j => j + #J) (add_left_injective #J))
  have h₃ := (iSupIndep_iff_finsetSum_eq_imp_eq _).mp h₂
    (insert j (range (Fintype.card ι + 1)))
    (fun k => if k ∈ range (Fintype.card ι + 1) then strandClass R K J k (φ J k) else 0)
    (fun k => if k = j then c else 0) (fun k _ => ⟨by
      split_ifs with h
      · exact (strandClass_mem (φ J k)).2
      · exact Submodule.zero_mem _, by
      split_ifs with h
      · exact h ▸ hcn
      · exact Submodule.zero_mem _⟩)
    (by
      rw [sum_ite_eq', ite_eq_left (mem_insert_self j _), sum_ite_mem,
        inter_eq_right.mpr (subset_insert j _), h₁]) j (mem_insert_self j _)
  rw [ite_eq_left rfl] at h₃
  rw [← h₃]
  split_ifs
  · exact ⟨_, rfl⟩
  · exact Submodule.zero_mem _

end Cochains

/-! ### Products -/

section Products

variable {ι : Type} [LinearOrder ι] {R : Type} [CommRing R]

/-- **The product cochain**: the value on `θ = σ ∪ τ`, where `σ = θ ∩ I` has `p` elements and
`τ = θ ∩ J` has `q` elements, is `± φ σ * ψ τ` with the sign of the permutation that sorts `σ`
followed by `τ`. It is a cochain on the join of the simplices on `I` and `J`. -/
def joinCochain (I J : Finset ι) (p q : ℕ) (φ ψ : Finset ι → R) (θ : Finset ι) : R :=
  if #(θ ∩ I) = p ∧ #(θ ∩ J) = q then
    swapSign R (θ ∩ I) (θ ∩ J) * (φ (θ ∩ I) * ψ (θ ∩ J)) else 0

/-- The sign of the product of the parts for `I` and `J`, if the second factor has the degree
`q - 1` as a simplicial cochain. -/
def joinSign (R : Type*) [CommRing R] (I J : Finset ι) (q : ℕ) : R :=
  (-1) ^ (q * #I) * swapSign R I J

theorem joinSign_mul_self (I J : Finset ι) (q : ℕ) : joinSign R I J q * joinSign R I J q = 1 := by
  rw [joinSign, mul_mul_mul_comm, swapSign_mul_self, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]

/-- The identity of the signs. -/
theorem swapSign_joinSign {I J θ : Finset ι} (hIJ : Disjoint I J) (hθ : θ ⊆ I ∪ J) :
    swapSign R (I \ θ) (J \ θ) * (swapSign R (θ ∩ I) I * swapSign R (θ ∩ J) J) =
      joinSign R I J #(θ ∩ J) * (swapSign R θ (I ∪ J) * swapSign R (θ ∩ I) (θ ∩ J)) := by
  have hdis : Disjoint (θ ∩ I) (θ ∩ J) := hIJ.mono inter_subset_right inter_subset_right
  have hI : θ ∩ I ∪ I \ θ = I := by rw [inter_comm, union_comm, sdiff_union_inter]
  have hJ : θ ∩ J ∪ J \ θ = J := by rw [inter_comm, union_comm, sdiff_union_inter]
  have dI : Disjoint (θ ∩ I) (I \ θ) := disjoint_sdiff.mono_left inter_subset_left
  have dJ : Disjoint (θ ∩ J) (J \ θ) := disjoint_sdiff.mono_left inter_subset_left
  have hu : θ = θ ∩ I ∪ θ ∩ J := by rw [← inter_union_distrib_left, inter_eq_left.mpr hθ]
  have e₁ (A : Finset ι) : swapSign R A J =
      swapSign R A (θ ∩ J) * swapSign R A (J \ θ) := by
    rw [← swapSign_union_right R dJ, hJ]
  have e₂ (B : Finset ι) : swapSign R I B =
      swapSign R (θ ∩ I) B * swapSign R (I \ θ) B := by
    rw [← swapSign_union_left R dI, hI]
  have e₃ : swapSign R θ (I ∪ J) = swapSign R (θ ∩ I) I * swapSign R (θ ∩ I) J *
      (swapSign R (θ ∩ J) I * swapSign R (θ ∩ J) J) := by
    conv_lhs => rw [hu]
    rw [swapSign_union_left R hdis, swapSign_union_right R hIJ, swapSign_union_right R hIJ]
  have hN : swapSign R I (θ ∩ J) * swapSign R (θ ∩ J) I = (-1) ^ (#(θ ∩ J) * #I) :=
    swapSign_mul_swapSign_comm R (hIJ.mono_right inter_subset_right)
  have hNN : ((-1 : R) ^ (#(θ ∩ J) * #I)) * (-1) ^ (#(θ ∩ J) * #I) = 1 := by
    rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
  have hC := swapSign_mul_self R (θ ∩ I) (θ ∩ J)
  have hD := swapSign_mul_self R (θ ∩ I) (J \ θ)
  rw [e₂] at hN
  rw [joinSign, e₃, e₂ J, e₁ (θ ∩ I), e₁ (I \ θ)]
  generalize ((-1 : R) ^ (#(θ ∩ J) * #I)) = n at *
  generalize swapSign R (I \ θ) (J \ θ) = a at *
  generalize swapSign R (I \ θ) (θ ∩ J) = b at *
  generalize swapSign R (θ ∩ I) (θ ∩ J) = c at *
  generalize swapSign R (θ ∩ I) (J \ θ) = d at *
  generalize swapSign R (θ ∩ J) I = e at *
  generalize swapSign R (θ ∩ I) I = s at *
  generalize swapSign R (θ ∩ J) J = t at *
  linear_combination -(n * (a * s * t) * c * c * d * d) * hN - (a * s * t) * c * c * d * d * hNN -
    (a * s * t) * d * d * hC - (a * s * t) * hD

variable [Fintype ι] {K : PreAbstractSimplicialComplex ι} {I J : Finset ι} {p q : ℕ}

omit [Fintype ι] in
/-- **The product of the elements of two simplicial cochains** is, on the monomials `u α * v ρ` with
disjoint `α` and `ρ`, the element of the product cochain with the sign `joinSign`. -/
theorem strandCochain_mul_sub_mem (hIJ : Disjoint I J) (φ ψ : Finset ι → R) (F : Set (Finset ι)) :
    strandCochain R I p φ * strandCochain R J q ψ -
      joinSign R I J q • strandCochain R (I ∪ J) (p + q) (joinCochain I J p q φ ψ) ∈
        modelIdeal R F := by
  intro α θ _ hd
  change (strandCochain R I p φ * strandCochain R J q ψ) α θ -
    joinSign R I J q * strandCochain R (I ∪ J) (p + q) (joinCochain I J p q φ ψ) α θ = 0
  by_cases h : α ∪ θ = I ∪ J
  · obtain ⟨rfl, hθ⟩ := eq_sdiff_of_disjoint hd h
    have h₁ := strand_mul (inStrand_strandCochain (R := R) (j := p) (φ := φ))
      (b := strandCochain R J q ψ) hIJ hθ
    have h₂ := strand_strandCochain (j := p + q) (φ := joinCochain I J p q φ ψ) hθ
    rw [strand] at h₁ h₂
    rw [h₁, h₂, strand_strandCochain inter_subset_right, strand_strandCochain inter_subset_right,
      joinCochain, sub_eq_zero]
    have hdis : Disjoint (θ ∩ I) (θ ∩ J) := hIJ.mono inter_subset_right inter_subset_right
    have hc : #θ = #(θ ∩ I) + #(θ ∩ J) := by
      rw [← card_union_of_disjoint hdis, ← inter_union_distrib_left, inter_eq_left.mpr hθ]
    by_cases hp : #(θ ∩ I) = p
    · by_cases hq : #(θ ∩ J) = q
      · rw [ite_eq_left hp, ite_eq_left hq, ite_eq_left (by omega), ite_eq_left ⟨hp, hq⟩]
        have := swapSign_joinSign (R := R) hIJ hθ
        rw [hq] at this
        linear_combination φ (θ ∩ I) * ψ (θ ∩ J) * this
      · rw [ite_eq_right hq, ite_eq_right fun h : _ ∧ _ => hq h.2, mul_zero, mul_zero, mul_zero,
          ite_self, mul_zero]
    · rw [ite_eq_right hp, ite_eq_right fun h : _ ∧ _ => hp h.1, zero_mul, mul_zero, mul_zero,
        ite_self, mul_zero]
  · rw [(inStrand_strandCochain.mul inStrand_strandCochain) _ _ h, inStrand_strandCochain _ _ h,
      mul_zero, sub_zero]

/-- The product cochain of two cocycles is a cocycle. -/
theorem joinCochain_mem_cocyclesOfCard (hIJ : Disjoint I J) {φ ψ : Finset ι → R}
    (hφ : φ ∈ cocyclesOfCard R (restrictFaces K I) p)
    (hψ : ψ ∈ cocyclesOfCard R (restrictFaces K J) q) :
    joinCochain I J p q φ ψ ∈ cocyclesOfCard R (restrictFaces K (I ∪ J)) (p + q) := by
  rw [← strandCochain_mem_modelCocycles_iff]
  have h₁ := mul_mem_modelCocycles (strandCochain_mem_modelCocycles_iff.mpr hφ)
    (strandCochain_mem_modelCocycles_iff.mpr hψ)
  have h₂ : joinSign R I J q • strandCochain R (I ∪ J) (p + q) (joinCochain I J p q φ ψ) ∈
      modelCocycles R K := by
    have h₃ := modelD_mem_modelIdeal (isLowerSet_augFaces K)
      (strandCochain_mul_sub_mem (p := p) (q := q) hIJ φ ψ (augFaces K))
    rw [map_sub] at h₃
    have h₄ := Submodule.sub_mem _ (mem_modelCocycles.mp h₁) h₃
    rwa [sub_sub_cancel] at h₄
  have h₃ := Submodule.smul_mem _ (joinSign R I J q) h₂
  rwa [smul_smul, joinSign_mul_self, one_smul] at h₃

/-- **The multiplication of the cohomology ring of a moment-angle complex** (I. V. Baskakov,
V. M. Buchstaber and T. E. Panov, 2004). For disjoint sets `I` and `J` the product of the classes of
a cocycle `φ` of `K_I` on the faces with `p` vertices and a cocycle `ψ` of `K_J` on the faces with
`q` vertices is the class of the product cochain with the sign
`(-1)^(q * |I|) * (-1)^#{(i, j) ∈ I × J : j < i}`. -/
theorem strandClass_mul (hIJ : Disjoint I J) (φ : cocyclesOfCard R (restrictFaces K I) p)
    (ψ : cocyclesOfCard R (restrictFaces K J) q) :
    strandClass R K I p φ * strandClass R K J q ψ = joinSign R I J q •
      strandClass R K (I ∪ J) (p + q) ⟨_, joinCochain_mem_cocyclesOfCard hIJ φ.2 ψ.2⟩ := by
  rw [strandClass_apply, strandClass_apply, strandClass_apply, ← map_mul, ← modelClass_mul,
    ← map_smul, ← map_smul]
  exact congrArg (complementRestrictEquiv R K) (modelClass_congr
    (Ideal.Quotient.eq.mpr (strandCochain_mul_sub_mem hIJ φ.1 ψ.1 (augFaces K))))

/-- The products of the classes for two intersecting sets are zero. -/
theorem strandClass_mul_of_not_disjoint (hIJ : ¬ Disjoint I J)
    (φ : cocyclesOfCard R (restrictFaces K I) p) (ψ : cocyclesOfCard R (restrictFaces K J) q) :
    strandClass R K I p φ * strandClass R K J q ψ = 0 :=
  mul_eq_zero_of_not_disjoint hIJ (strandClass_mem φ).1 (strandClass_mem ψ).1

/-- The product cochain of a cocycle of `K_I` and a cocycle of `K_J` is a cocycle of the join of
`K_I` and `K_J`, which contains `K_{I ∪ J}`. Hence the product factors through the cohomology of the
join. -/
theorem joinCochain_mem_cocyclesOfCard_partialJoin (hIJ : Disjoint I J) {φ ψ : Finset ι → R}
    (hφ : φ ∈ cocyclesOfCard R (restrictFaces K I) p)
    (hψ : ψ ∈ cocyclesOfCard R (restrictFaces K J) q) : joinCochain I J p q φ ψ ∈
      cocyclesOfCard R (restrictFaces (partialJoin K I J) (I ∪ J)) (p + q) := by
  refine joinCochain_mem_cocyclesOfCard hIJ (mem_cocyclesOfCard.mpr ?_)
    (mem_cocyclesOfCard.mpr ?_)
  · rintro σ ⟨⟨hσ, hI⟩, hc⟩
    have := (mem_augFaces_partialJoin.mp hσ).1
    rw [inter_eq_left.mpr hI] at this
    exact mem_cocyclesOfCard.mp hφ σ ⟨⟨this, hI⟩, hc⟩
  · rintro σ ⟨⟨hσ, hJ⟩, hc⟩
    have := (mem_augFaces_partialJoin.mp hσ).2
    rw [inter_eq_left.mpr hJ] at this
    exact mem_cocyclesOfCard.mp hψ σ ⟨⟨this, hJ⟩, hc⟩

end Products

end TopComb.MomentAngleTor
