module

public import TopComb.GraphComplexes.AlexanderDuality

/-!
# Reduced simplicial cohomology by the number of vertices

Let `S` be a family of finite sets that contains with a set all its subsets, and let `R` be a
commutative ring. This file defines the reduced simplicial cohomology of `S` at the functions on the
faces with `j` vertices, for all `j ≥ 0`. This is the degree `j - 1`, and the degree `-1` is
included: the cohomology of the family `{∅}` is `R` for `j = 0`.

## Main definitions and statements

* `TopComb.PolyhedralProducts.CohomologyOfCard R S j`: the cohomology `H̃^{j - 1}(S; R)`. For
  `j = d + 1` it is `TopComb.SetChain.RedCohom R S d`.
* `subsingleton_cohomologyOfCard_of_univ_mem`: the cohomology of a simplex vanishes.
* `cohomologyOfCardZeroEquiv`, `nonempty_cohomologyOfCard_top_equiv`: combinatorial Alexander
  duality in the two extreme degrees, which complete `TopComb.SetChain.alexanderDualityEquiv`.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain

namespace TopComb.PolyhedralProducts

section Basic

variable {α : Type*} [LinearOrder α] (R : Type*) [CommRing R] (S : Set (Finset α))

/-- The cocycles on the faces with `j` vertices: the functions whose sum with signs over the
boundary of each face with `j + 1` vertices is zero. -/
def cocyclesOfCard (j : ℕ) : Submodule R (Finset α → R) :=
  ⨅ t ∈ faces S (j + 1), LinearMap.ker
    (∑ v ∈ t, sgn R t v • (LinearMap.proj (t.erase v) : (Finset α → R) →ₗ[R] R))

/-- The coboundaries on the faces with `j` vertices. Only the values on the faces are relevant. -/
def coboundariesOfCard (j : ℕ) : Submodule R (Finset α → R) where
  carrier := {φ | ∃ ψ : Finset α → R, ∀ t ∈ faces S j, φ t = pair R ψ (bdFace R t)}
  add_mem' := by
    rintro φ φ' ⟨ψ, hψ⟩ ⟨ψ', hψ'⟩
    refine ⟨ψ + ψ', fun t ht => ?_⟩
    rw [Pi.add_apply, hψ t ht, hψ' t ht]
    simp only [pair_bdFace, Pi.add_apply, mul_add, sum_add_distrib]
  zero_mem' := ⟨0, fun t _ => by simp [pair_bdFace]⟩
  smul_mem' := by
    rintro r φ ⟨ψ, hψ⟩
    refine ⟨r • ψ, fun t ht => ?_⟩
    rw [Pi.smul_apply, hψ t ht]
    simp only [pair_bdFace, Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, ← Finset.mul_sum]

/-- The reduced simplicial cohomology of `S` on the faces with `j` vertices, that is, in degree
`j - 1`. -/
abbrev CohomologyOfCard (j : ℕ) : Type _ :=
  cocyclesOfCard R S j ⧸ (coboundariesOfCard R S j).submoduleOf (cocyclesOfCard R S j)

variable {R S}

theorem mem_cocyclesOfCard {j : ℕ} {φ : Finset α → R} :
    φ ∈ cocyclesOfCard R S j ↔ ∀ t ∈ faces S (j + 1), pair R φ (bdFace R t) = 0 := by
  simp [cocyclesOfCard, pair_bdFace, Submodule.mem_iInf]

/-- In nonnegative degrees the cohomology is the reduced cohomology `RedCohom`. -/
def cohomologyOfCardSuccEquiv (d : ℕ) : CohomologyOfCard R S (d + 1) ≃ₗ[R] RedCohom R S d :=
  have h : cocyclesOfCard R S (d + 1) = cocycles R S d :=
    Submodule.ext fun _ => mem_cocyclesOfCard
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ h) (by
    ext φ
    simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap]
    constructor
    · rintro ⟨ψ, hψ, rfl⟩
      exact hψ
    · exact fun hφ => ⟨⟨φ.1, h.ge φ.2⟩, hφ, rfl⟩)

/-- The cohomology vanishes if every cocycle is a coboundary. -/
theorem subsingleton_cohomologyOfCard {j : ℕ}
    (h : ∀ φ ∈ cocyclesOfCard R S j, φ ∈ coboundariesOfCard R S j) :
    Subsingleton (CohomologyOfCard R S j) :=
  subsingleton_of_forall_eq 0 fun x => by
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h φ.1 φ.2)

/-- The cohomology vanishes in the degrees without faces. -/
theorem subsingleton_cohomologyOfCard_of_faces_eq_empty {j : ℕ} (h : faces S j = ∅) :
    Subsingleton (CohomologyOfCard R S j) :=
  subsingleton_cohomologyOfCard fun _ _ => ⟨0, fun t ht => absurd (h ▸ ht) (Set.notMem_empty t)⟩

/-- **The cone formula for cochains.** For every function `φ` and every vertex `v` there is a
function whose coboundary agrees with `φ` on the sets `t` that contain `v` and on the sets `t` for
which the coboundary of `φ` vanishes on `t ∪ {v}`. -/
theorem exists_eq_pair_bdFace (φ : Finset α → R) (v : α) :
    ∃ ψ : Finset α → R, ∀ t, (v ∉ t → pair R φ (bdFace R (insert v t)) = 0) →
      φ t = pair R ψ (bdFace R t) := by
  refine ⟨fun t => pair R φ (cone R v (single t 1)), fun t ht => ?_⟩
  have h₁ : pair R (fun t => pair R φ (cone R v (single t 1))) =
      pair R φ ∘ₗ cone R v := pair_eq_of_forall (pair R φ ∘ₗ cone R v)
  have h₂ := bd_cone_eq (R := R) v (single t 1)
  have h₃ : pair R φ (bd R (cone R v (single t 1))) = 0 := by
    by_cases hv : v ∈ t
    · rw [cone_single, coneFace_of_mem R hv, smul_zero, map_zero, map_zero]
    · rw [cone_single, coneFace_of_notMem R hv, one_smul, map_smul, map_smul, bd_single_one,
        ht hv, smul_zero]
  rw [h₁, LinearMap.comp_apply, ← bd_single_one, ← sub_sub_self (single t (1 : R))
    (cone R v (bd R (single t 1))), ← h₂, map_sub, h₃, sub_zero, pair_single, one_mul]

/-- The value of a coboundary on the boundary of a set vanishes. -/
theorem pair_pair_bdFace (ψ : Finset α → R) (s : Finset α) :
    pair R (fun t => pair R ψ (bdFace R t)) (bdFace R s) = 0 := by
  have h : pair R (fun t => pair R ψ (bdFace R t)) = pair R ψ ∘ₗ bd R := by
    rw [← pair_eq_of_forall (pair R ψ ∘ₗ bd R)]
    simp only [LinearMap.comp_apply, bd_single_one]
  rw [h, LinearMap.comp_apply, bd_bdFace, map_zero]

/-- **The cohomology of a simplex vanishes.** -/
theorem subsingleton_cohomologyOfCard_of_univ_mem [Fintype α] [Nonempty α]
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (h : univ ∈ S) (j : ℕ) :
    Subsingleton (CohomologyOfCard R S j) := by
  obtain ⟨v⟩ := ‹Nonempty α›
  refine subsingleton_cohomologyOfCard fun φ hφ => ?_
  obtain ⟨ψ, hψ⟩ := exists_eq_pair_bdFace φ v
  exact ⟨ψ, fun t ht => hψ t fun hv => mem_cocyclesOfCard.mp hφ _
    ⟨hS _ h _ (subset_univ _), by rw [card_insert_of_notMem hv, ht.2]⟩⟩

/-- The cohomology of the family `{∅}` in degree `-1` is the ring of coefficients. -/
theorem nonempty_cohomologyOfCard_zero_equiv (h₀ : ∅ ∈ S) (h : ∀ v, {v} ∉ S) :
    Nonempty (CohomologyOfCard R S 0 ≃ₗ[R] R) := by
  let Φ : cocyclesOfCard R S 0 →ₗ[R] R :=
    (LinearMap.proj (∅ : Finset α) : (Finset α → R) →ₗ[R] R) ∘ₗ Submodule.subtype _
  have hΦ : Function.Surjective Φ := fun r => ⟨⟨fun _ => r, mem_cocyclesOfCard.mpr fun t ht => by
    obtain ⟨v, rfl⟩ := card_eq_one.mp ht.2
    exact absurd ht.1 (h v)⟩, rfl⟩
  refine ⟨(Submodule.quotEquivOfEq _ _ ?_).trans (Φ.quotKerEquivOfSurjective hΦ)⟩
  ext φ
  constructor
  · rintro ⟨ψ, hψ⟩
    exact (hψ ∅ ⟨h₀, card_empty⟩).trans (by simp [bdFace])
  · intro hφ
    refine ⟨0, fun t ht => ?_⟩
    obtain rfl := card_eq_zero.mp ht.2
    exact (show φ.1 ∅ = 0 from hφ).trans (by simp [bdFace])

end Basic

/-! ### Alexander duality in the extreme degrees -/

section Duality

variable {α : Type*} [LinearOrder α] [Fintype α] {R : Type*} [CommRing R] {S : Set (Finset α)}

/-- **Alexander duality in the top degree of the cohomology**, if the family of the dual faces has
no vertex: then `S` contains all sets with `n - 1` elements, and the cohomology of `S` on these sets
is the ring of coefficients. -/
theorem nonempty_cohomologyOfCard_top_equiv {j : ℕ} (hj : j + 1 = Fintype.card α) (hu : univ ∉ S)
    (h : ∀ v, univ.erase v ∈ S) : Nonempty (CohomologyOfCard R S j ≃ₗ[R] R) := by
  obtain ⟨v⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have huniv : ∀ t : Finset α, t.card = j + 1 → t = univ := fun t ht =>
    (card_eq_iff_eq_univ t).mp (ht.trans hj)
  let Φ : cocyclesOfCard R S j →ₗ[R] R := (∑ v, sgn R univ v •
    (LinearMap.proj (univ.erase v) : (Finset α → R) →ₗ[R] R)) ∘ₗ Submodule.subtype _
  have hΦ : ∀ φ, Φ φ = pair R φ.1 (bdFace R univ) := fun φ => by simp [Φ, pair_bdFace]
  have hsurj : Function.Surjective Φ := fun r => by
    refine ⟨⟨fun t => if t = univ.erase v then sgn R univ v * r else 0,
      mem_cocyclesOfCard.mpr fun t ht => absurd (huniv t ht.2 ▸ ht.1) hu⟩, ?_⟩
    rw [hΦ, pair_bdFace, Finset.sum_eq_single v]
    · simp only [↓reduceIte, ← mul_assoc]
      rw [sgn, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    · intro w _ hw
      refine (congrArg _ (ite_eq_right fun h' => ?_)).trans (mul_zero _)
      have := h' ▸ notMem_erase w univ
      exact this (mem_erase.mpr ⟨hw, mem_univ w⟩)
    · exact fun h' => absurd (mem_univ v) h'
  refine ⟨(Submodule.quotEquivOfEq _ _ ?_).trans (Φ.quotKerEquivOfSurjective hsurj)⟩
  ext φ
  rw [LinearMap.mem_ker, hΦ]
  constructor
  · rintro ⟨ψ, hψ⟩
    rw [← pair_pair_bdFace ψ univ, pair_bdFace, pair_bdFace]
    refine sum_congr rfl fun w hw => congrArg _ (hψ _ ⟨h w, ?_⟩)
    rw [card_erase_of_mem hw, card_univ]
    omega
  · intro hφ
    obtain ⟨ψ, hψ⟩ := exists_eq_pair_bdFace φ.1 v
    refine ⟨ψ, fun t ht => hψ t fun hv => ?_⟩
    rw [huniv (insert v t) (by rw [card_insert_of_notMem hv, ht.2])]
    exact hφ

/-- **Alexander duality in the top degree of the cohomology**, if the family of the dual faces has
a vertex: the cohomology of `S` on the sets with `n - 1` elements vanishes. -/
theorem subsingleton_cohomologyOfCard_top {j : ℕ} (hj : j + 1 = Fintype.card α) {v : α}
    (h : univ.erase v ∉ S) : Subsingleton (CohomologyOfCard R S j) := by
  refine subsingleton_cohomologyOfCard fun φ _ => ?_
  obtain ⟨ψ, hψ⟩ := exists_eq_pair_bdFace φ v
  refine ⟨ψ, fun t ht => hψ t fun hv => absurd ht.1 ?_⟩
  have : t = univ.erase v := eq_of_subset_of_card_le
    (fun w hw => mem_erase.mpr ⟨fun h' => hv (h' ▸ hw), mem_univ w⟩) (by
      rw [card_erase_of_mem (mem_univ v), card_univ, ht.2]
      omega)
  rwa [this]

/-- **Alexander duality in degree `-1` of the cohomology**: the cohomology of the family of the dual
faces of `S` in degree `-1` is the homology of `S` in the degree `n - 2`. -/
def cohomologyOfCardZeroEquiv {i : ℕ} (hi : i + 2 = Fintype.card α) (h₀ : univ ∉ S) :
    CohomologyOfCard R (dualFaces S) 0 ≃ₗ[R] RedHom R S i := by
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hcoeff : ∀ (r : R) (v : α), (r • bdFace R (univ : Finset α)) (univ.erase v) =
      r * sgn R univ v := fun r v => by
    rw [Finsupp.smul_apply, bdFace_apply, Finset.sum_eq_single v]
    · simp
    · intro w _ hw
      refine ite_eq_right fun h => ?_
      have := h ▸ notMem_erase w univ
      exact this (mem_erase.mpr ⟨hw, mem_univ w⟩)
    · exact fun h => absurd (mem_univ v) h
  have hsgn : ∀ v : α, sgn R univ v * sgn R univ v = 1 := fun v => by
    rw [sgn, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  -- the value at `∅` of a cocycle vanishes if there is a vertex
  have hdual : ∀ v : α, ({v} : Finset α) ∈ dualFaces S ↔ univ.erase v ∉ S := fun v => by
    rw [dualFaces, Set.mem_ofPred_eq]
    have : ({v} : Finset α)ᶜ = univ.erase v := by ext; simp
    rw [this]
  have hval : ∀ φ : Finset α → R, φ ∈ cocyclesOfCard R (dualFaces S) 0 ↔
      ∀ v, univ.erase v ∉ S → φ ∅ = 0 := fun φ => by
    rw [mem_cocyclesOfCard]
    constructor
    · intro h v hv
      have := h {v} ⟨(hdual v).mpr hv, card_singleton v⟩
      rw [pair_bdFace, sum_singleton, erase_singleton] at this
      have h' := congrArg (sgn R {v} v * ·) this
      simpa [sgn, ← mul_assoc, ← pow_add, ← two_mul, pow_mul] using h'
    · rintro h t ⟨ht, hc⟩
      obtain ⟨v, rfl⟩ := card_eq_one.mp hc
      rw [pair_bdFace, sum_singleton, erase_singleton, h v ((hdual v).mp ht), mul_zero]
  have hmem : ∀ φ ∈ cocyclesOfCard R (dualFaces S) 0,
      φ ∅ • bdFace R (univ : Finset α) ∈ cycles R S i := fun φ hφ => by
    refine ⟨(supp_iff R).mpr fun s hs => ?_, ?_⟩
    · rw [Finsupp.smul_apply, bdFace_apply] at hs
      obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul hs)
      obtain rfl : univ.erase v = s := by
        by_contra h
        exact hv (ite_eq_right h)
      refine ⟨by_contra fun h => hs ?_, ?_⟩
      · rw [(hval φ).mp hφ v h, zero_smul]
      · rw [card_erase_of_mem (mem_univ v), card_univ]
        omega
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul, bd_bdFace, smul_zero]
  let Φ : cocyclesOfCard R (dualFaces S) 0 →ₗ[R] RedHom R S i := homClass R S i ∘ₗ
    { toFun := fun φ => ⟨φ.1 ∅ • bdFace R univ, hmem φ.1 φ.2⟩
      map_add' := fun φ ψ => Subtype.ext (add_smul _ _ _)
      map_smul' := fun r φ => Subtype.ext (mul_smul _ _ _) }
  have hΦ : ∀ φ, Φ φ = homClass R S i ⟨φ.1 ∅ • bdFace R univ, hmem φ.1 φ.2⟩ := fun _ => rfl
  have hker : (coboundariesOfCard R (dualFaces S) 0).submoduleOf
      (cocyclesOfCard R (dualFaces S) 0) = LinearMap.ker Φ := by
    have h₁ : ∅ ∈ dualFaces S := by
      rw [dualFaces, Set.mem_ofPred_eq, compl_empty]
      exact h₀
    ext φ
    rw [LinearMap.mem_ker, hΦ, homClass_eq_zero_iff]
    constructor
    · rintro ⟨ψ, hψ⟩
      have : φ.1 ∅ = 0 := (hψ ∅ ⟨h₁, card_empty⟩).trans (by simp [bdFace])
      simp only [this, zero_smul]
      exact zero_mem _
    · rintro ⟨c, hc, hcb⟩
      have hc0 : c = 0 := Finsupp.ext fun s => by
        by_contra h
        obtain ⟨hs, hcard⟩ := (supp_iff R).mp hc s h
        exact h₀ ((card_eq_iff_eq_univ s).mp (hcard.trans hi) ▸ hs)
      obtain ⟨v⟩ := hne
      have h₂ := hcoeff (φ.1 ∅) v
      rw [← show bd R c = φ.1 ∅ • bdFace R univ from hcb, hc0, map_zero, Finsupp.zero_apply] at h₂
      have h₃ : φ.1 ∅ = 0 := by
        have := congrArg (· * sgn R univ v) h₂
        simpa [mul_assoc, hsgn] using this.symm
      refine ⟨0, fun t ht => ?_⟩
      obtain rfl := card_eq_zero.mp ht.2
      exact h₃.trans (by simp [bdFace])
  have hsurj : Function.Surjective Φ := by
    intro x
    obtain ⟨z, rfl⟩ := homClass_surjective i x
    obtain ⟨y, hy, hyz⟩ := exists_bd_eq_of_card (n := i + 1) (z := z.1)
      ((supp_iff R).mpr fun s hs => ⟨trivial, ((supp_iff R).mp z.2.1 s hs).2⟩) z.2.2
    have hy' : y = single univ (y univ) := Finsupp.ext fun s => by
      by_cases hs : s = univ
      · rw [hs, single_eq_same]
      · rw [single_eq_of_ne hs]
        by_contra h
        exact hs ((card_eq_iff_eq_univ s).mp (((supp_iff R).mp hy s h).2.trans hi))
    have hz : z.1 = y univ • bdFace R univ := by rw [← hyz, hy', bd_single, single_eq_same]
    have hφ : (fun _ => y univ) ∈ cocyclesOfCard R (dualFaces S) 0 := (hval _).mpr fun v hv => by
      have h₂ := hcoeff (y univ) v
      rw [← hz] at h₂
      have h₃ : z.1 (univ.erase v) = 0 := by
        by_contra h
        exact hv ((supp_iff R).mp z.2.1 _ h).1
      have := congrArg (· * sgn R univ v) (h₂.symm.trans h₃)
      simpa [mul_assoc, hsgn] using this
    exact ⟨⟨_, hφ⟩, (hΦ _).trans (congrArg _ (Subtype.ext hz.symm))⟩
  exact (Submodule.quotEquivOfEq _ _ hker).trans (Φ.quotKerEquivOfSurjective hsurj)

end Duality

end TopComb.PolyhedralProducts
