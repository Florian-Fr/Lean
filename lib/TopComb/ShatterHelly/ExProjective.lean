module

public import TopComb.ShatterHelly.ExBetti
public import TopComb.ShatterHelly.TopDefs
public import Mathlib.LinearAlgebra.Projectivization.Constructions
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The hyperplanes of a finite projective space as finite subsets of `ℝ^d`

Let `F` be a field with `q` elements and `d ≥ 1`. The projective space of dimension `d + 1` over `F`
has `N_{d+2}` points and `N_{d+2}` hyperplanes, where
`N_k = 1 + q + ⋯ + q^(k-1) = (q^k - 1)/(q - 1)`, and every hyperplane has `N_{d+1}` points.
Realize the points as distinct points of `ℝ^d`. Then the hyperplanes become `N_{d+2}` sets of
`N_{d+1}` points, any `d + 1` of them have a common point, the intersections satisfy
`b_0 ≤ N_{d+1}` and have no homology in positive degrees, and every point lies in at most
`N_{d+1}` of the sets, that is, in less than the fraction `1/q` of them.

## Main results

* `TopComb.ShatterHelly.card_orthogonal`: a hyperplane has `N_{d+1}` points.
* `TopComb.ShatterHelly.exists_orthogonal`: any `d + 1` hyperplanes have a common point.
* `TopComb.ShatterHelly.projective_example`: the family in `ℝ^d`.
-/

@[expose] public section

noncomputable section

open Finset Module Projectivization

open scoped LinearAlgebra.Projectivization

namespace TopComb.ShatterHelly

variable {F : Type} [Field F] [Fintype F] {m : ℕ}

/-- The linear form `v ↦ v ⬝ w`. -/
def dotForm (w : Fin m → F) : (Fin m → F) →ₗ[F] F where
  toFun v := v ⬝ᵥ w
  map_add' _ _ := add_dotProduct _ _ _
  map_smul' _ _ := smul_dotProduct _ _ _

omit [Fintype F] in
theorem finrank_ker_dotForm {w : Fin m → F} (hw : w ≠ 0) :
    finrank F (LinearMap.ker (dotForm w)) = m - 1 := by
  classical
  have hsurj : LinearMap.range (dotForm w) = ⊤ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    refine LinearMap.range_eq_top.2 fun c => ⟨Pi.single i (c / w i), ?_⟩
    simp only [dotForm, LinearMap.coe_mk, AddHom.coe_mk, single_dotProduct]
    exact div_mul_cancel₀ c hi
  have h := LinearMap.finrank_range_add_finrank_ker (dotForm w)
  rw [hsurj, finrank_top, finrank_self, finrank_fin_fun] at h
  omega

/-- **The points of a hyperplane.** In the projective space `ℙ(F^m)` the points orthogonal to a
given point form a projective space of dimension `m - 2`; there are `N_{m-1}` of them. -/
theorem card_orthogonal (w : ℙ F (Fin m → F)) :
    Nat.card {p : ℙ F (Fin m → F) // orthogonal p w} =
      ∑ i ∈ range (m - 1), (Fintype.card F) ^ i := by
  classical
  set W := LinearMap.ker (dotForm w.rep)
  have hW : finrank F W = m - 1 := finrank_ker_dotForm w.rep_ne_zero
  have hinj : Function.Injective (W.subtype) := Subtype.val_injective
  let f : ℙ F W → ℙ F (Fin m → F) := Projectivization.map W.subtype hinj
  have hf : Function.Injective f := Projectivization.map_injective _ hinj
  have hrange : ∀ p, orthogonal p w ↔ p ∈ Set.range f := by
    intro p
    constructor
    · intro hp
      have hmem : p.rep ∈ W := by
        have : orthogonal (mk F p.rep p.rep_ne_zero) (mk F w.rep w.rep_ne_zero) := by
          rwa [mk_rep, mk_rep]
        exact (orthogonal_mk _ _).1 this
      refine ⟨mk F ⟨p.rep, hmem⟩ fun h => p.rep_ne_zero (congrArg Subtype.val h), ?_⟩
      simp only [f, map_mk, Submodule.subtype_apply]
      exact mk_rep p
    · rintro ⟨p', rfl⟩
      induction p' using Projectivization.ind with
      | h v hv =>
        simp only [f, map_mk, Submodule.subtype_apply]
        have hv' : (v : Fin m → F) ≠ 0 := fun h => hv (Subtype.ext h)
        rw [← mk_rep w, orthogonal_mk]
        exact v.2
  have e : {p : ℙ F (Fin m → F) // orthogonal p w} ≃ ℙ F W :=
    (Equiv.subtypeEquivRight hrange).trans (Equiv.ofInjective f hf).symm
  rw [Nat.card_congr e, card_of_finrank (h := hW), Nat.card_eq_fintype_card]

/-- **Any `m - 1` hyperplanes of `ℙ(F^m)` have a common point.** -/
theorem exists_orthogonal (s : Finset (ℙ F (Fin m → F))) (hs : s.card + 1 ≤ m) :
    ∃ p : ℙ F (Fin m → F), ∀ w ∈ s, orthogonal p w := by
  classical
  let L : (Fin m → F) →ₗ[F] (s → F) := LinearMap.pi fun w => dotForm (w : ℙ F _).rep
  have hker : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    omega)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨mk F v hv0, fun w hw => ?_⟩
  rw [← mk_rep w, orthogonal_mk]
  have := congrFun (LinearMap.mem_ker.1 hv) ⟨w, hw⟩
  simpa [L, dotForm] using this

/-- `N_{k+1} = q N_k + 1`. -/
theorem sum_range_succ_pow (q k : ℕ) :
    ∑ i ∈ range (k + 1), q ^ i = q * ∑ i ∈ range k, q ^ i + 1 := by
  rw [sum_range_succ', mul_sum]
  simp [pow_succ']

open Classical in
/-- **Example (hyperplanes of a finite projective space).** Let `F` be a field with `q` elements,
`d ≥ 1`, `N_k = 1 + q + ⋯ + q^(k-1)`, and let `K` be any field. There is a family of
`n = N_{d+2}` subsets of `ℝ^d`, each consisting of `N_{d+1}` points, such that any `d + 1` members
have a common point, the homology over `K` of every intersection of members is finite-dimensional
with `b_0 ≤ N_{d+1}` and `b_j = 0` for `j > 0`, and every point lies in at most `N_{d+1}` members,
where `q N_{d+1} < n`. -/
theorem projective_example (F : Type) [Field F] [Fintype F] (K : Type) [Field K] {d : ℕ}
    (hd : 1 ≤ d) :
    ∃ (n : ℕ) (A : Fin n → Set (EuclideanSpace ℝ (Fin d))),
      n = ∑ i ∈ range (d + 2), Fintype.card F ^ i ∧
      (∀ i, (A i).ncard = ∑ k ∈ range (d + 1), Fintype.card F ^ k) ∧
      (∀ S : Finset (Fin n), S.card ≤ d + 1 → (inter A S).Nonempty) ∧
      (∀ S : Finset (Fin n), S.Nonempty → ∀ j, Module.Finite K (fieldHomology K (inter A S) j) ∧
        bettiInter K A S j ≤ if j = 0 then ∑ k ∈ range (d + 1), Fintype.card F ^ k else 0) ∧
      (∀ x, (univ.filter fun i => x ∈ A i).card ≤ ∑ k ∈ range (d + 1), Fintype.card F ^ k) ∧
      Fintype.card F * ∑ k ∈ range (d + 1), Fintype.card F ^ k < n := by
  classical
  let P := ℙ F (Fin (d + 2) → F)
  let _ : Fintype P := Fintype.ofFinite P
  let e : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let j₀ : Fin d := ⟨0, hd⟩
  let ρ : P → EuclideanSpace ℝ (Fin d) := fun p => ((e p : ℕ) : ℝ) • EuclideanSpace.single j₀ 1
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x => x j₀
  have hg : Continuous g := by fun_prop
  have hgρ (p : P) : g (ρ p) = ((e p : ℕ) : ℝ) := by simp [g, ρ]
  have hρ : Function.Injective ρ := fun p p' h => by
    have := congrArg g h
    rw [hgρ, hgρ] at this
    exact e.injective (Fin.ext (by exact_mod_cast this))
  have hcardO (w : P) : (univ.filter fun p : P => orthogonal p w).card =
      ∑ k ∈ range (d + 1), Fintype.card F ^ k := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, card_orthogonal]
    rfl
  let A : Fin (Fintype.card P) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun i => ρ '' {p | orthogonal p (e.symm i)}
  have hmemA {i : Fin (Fintype.card P)} {p : P} : ρ p ∈ A i ↔ orthogonal p (e.symm i) := by
    simp only [A, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨p', hp', h⟩ => hρ h ▸ hp', fun h => ⟨p, h, rfl⟩⟩
  have hn : Fintype.card P = ∑ i ∈ range (d + 2), Fintype.card F ^ i := by
    rw [← Nat.card_eq_fintype_card, card_of_finrank (h := finrank_fin_fun F),
      Nat.card_eq_fintype_card]
  refine ⟨Fintype.card P, A, hn, fun i => ?_, fun S hS => ?_, fun S hS j => ?_, fun x => ?_, ?_⟩
  · rw [Set.ncard_image_of_injective _ hρ, ← hcardO (e.symm i), ← Set.ncard_coe_finset]
    congr 1
    ext p
    simp
  · obtain ⟨p, hp⟩ := exists_orthogonal (S.image e.symm) (by
      have := card_image_le (s := S) (f := e.symm)
      omega)
    refine ⟨ρ p, mem_inter.2 fun i hi => hmemA.2 (hp _ (mem_image_of_mem _ hi))⟩
  · obtain ⟨i₀, hi₀⟩ := hS
    let V : Finset ℝ := (univ.filter fun p : P => orthogonal p (e.symm i₀)).image
      fun p => ((e p : ℕ) : ℝ)
    have hsub : inter A S ⊆ A i₀ := fun x hx => mem_inter.1 hx i₀ hi₀
    have hV : ∀ y ∈ inter A S, g y ∈ V := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := hsub hy
      rw [hgρ]
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hp⟩)
    have hc : ∀ v : ℝ, Convex ℝ (inter A S ∩ g ⁻¹' {v}) := by
      intro v
      refine Set.Subsingleton.convex fun y hy y' hy' => ?_
      obtain ⟨p, -, rfl⟩ := hsub hy.1
      obtain ⟨p', -, rfl⟩ := hsub hy'.1
      have h1 : g (ρ p) = g (ρ p') := hy.2.trans hy'.2.symm
      rw [hgρ, hgρ] at h1
      have hpp : p = p' := e.injective (Fin.ext (by exact_mod_cast h1))
      rw [hpp]
    obtain ⟨h1, h2⟩ := finite_betti_of_convex_fibres K (inter A S) g hg V hV hc j
    refine ⟨h1, h2.trans ?_⟩
    split_ifs
    · exact card_image_le.trans (hcardO _).le
    · exact le_rfl
  · by_cases hx : ∃ p, ρ p = x
    · obtain ⟨p, rfl⟩ := hx
      rw [← hcardO p]
      refine card_le_card_of_injOn (fun i => e.symm i) (fun i hi => ?_) e.symm.injective.injOn
      have hi' := hmemA.1 (mem_filter.1 hi).2
      exact mem_filter.2 ⟨mem_univ _, orthogonal_comm.1 hi'⟩
    · push Not at hx
      refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ hi => ?_)).le.trans (Nat.zero_le _)
      obtain ⟨p, -, hp⟩ := hi
      exact hx p hp
  · rw [hn, sum_range_succ_pow (Fintype.card F) (d + 1)]
    omega

end TopComb.ShatterHelly
