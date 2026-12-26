module

public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.MvPolynomial.RegularSequence
public import TopComb.FaceRing.LinearForms

/-!
# Regular sequences: exact sequences, products, and linear forms on polynomial rings

* `TopComb.FaceRing.isWeaklyRegular_of_exact`: the behaviour of the depth in a short exact sequence
  `0 → A → B → C → 0`, for initial segments of one sequence: if the first `n + 1` elements are
  weakly regular on `B` and the first `n` elements are weakly regular on `C`, then the first `n + 1`
  elements are weakly regular on `A`.
* `TopComb.FaceRing.isWeaklyRegular_pi`: products of modules.
* `TopComb.FaceRing.isWeaklyRegular_quotient_ker_toFace`: linear forms whose restrictions to a face
  `σ` are a basis of the linear forms on `σ` are a weakly regular sequence on the polynomial ring of
  `σ`.
-/

@[expose] public section

open RingTheory.Sequence Pointwise

namespace TopComb.FaceRing

section Modules

variable {R : Type*} [CommRing R]

theorem isWeaklyRegular_take {M : Type*} [AddCommGroup M] [Module R M] {rs : List R}
    (h : IsWeaklyRegular M rs) (n : ℕ) : IsWeaklyRegular M (rs.take n) := by
  rw [← List.take_append_drop n rs, isWeaklyRegular_append_iff] at h
  exact h.1

/-- **Regular sequences in short exact sequences.** Let `0 → A → B → C → 0` be exact. If the first
`n + 1` elements of a sequence are weakly regular on `B` and the first `n` are weakly regular on
`C`, then the first `n + 1` are weakly regular on `A`. -/
theorem isWeaklyRegular_of_exact (n : ℕ) (rs : List R) {A B C : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hB : IsWeaklyRegular B (rs.take (n + 1))) (hC : IsWeaklyRegular C (rs.take n)) :
    IsWeaklyRegular A (rs.take (n + 1)) := by
  induction n generalizing rs A B C with
  | zero =>
    rcases rs with _ | ⟨r, rs⟩
    · exact IsWeaklyRegular.nil R A
    · rw [List.take_succ_cons, List.take_zero, isWeaklyRegular_singleton_iff] at hB ⊢
      exact hB.of_injective f hf
  | succ n ih =>
    rcases rs with _ | ⟨r, rs⟩
    · exact IsWeaklyRegular.nil R A
    · rw [List.take_succ_cons, isWeaklyRegular_cons_iff] at hB hC ⊢
      refine ⟨hB.1.of_injective f hf, ih rs (QuotSMulTop.map r f) (QuotSMulTop.map r g) ?_
        (QuotSMulTop.map_exact r hfg hg) (QuotSMulTop.map_surjective r hg) hB.2 hC.2⟩
      have h0 : Function.Exact (0 : A →ₗ[R] A) f := by
        intro x
        rw [map_eq_zero_iff f hf]
        exact ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
      have h1 := QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last h0 hfg hC.1
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨y, hy⟩ := (h1 x).mp hx
      rw [← hy, map_zero, LinearMap.zero_apply]

/-- A sequence that is weakly regular on each factor is weakly regular on the product. -/
theorem isWeaklyRegular_pi (rs : List R) {κ : Type*} {M : κ → Type*} [∀ c, AddCommGroup (M c)]
    [∀ c, Module R (M c)] (h : ∀ c, IsWeaklyRegular (M c) rs) : IsWeaklyRegular (∀ c, M c) rs := by
  induction rs generalizing M with
  | nil => exact IsWeaklyRegular.nil R _
  | cons r rs ih =>
    simp only [isWeaklyRegular_cons_iff] at h
    refine (isWeaklyRegular_cons_iff _ r rs).mpr ⟨fun x y hxy => funext fun c =>
      (h c).1 (congrFun hxy c), ?_⟩
    let φ : (∀ c, M c) →ₗ[R] ∀ c, QuotSMulTop r (M c) :=
      LinearMap.pi fun c => (Submodule.mkQ _).comp (LinearMap.proj c)
    have hφ : Function.Surjective φ := fun y => by
      choose x hx using fun c => Submodule.mkQ_surjective _ (y c)
      exact ⟨x, funext hx⟩
    have hker : r • (⊤ : Submodule R (∀ c, M c)) = LinearMap.ker φ := by
      ext x
      rw [LinearMap.mem_ker]
      constructor
      · rintro ⟨y, -, rfl⟩
        exact funext fun c => (Submodule.Quotient.mk_eq_zero _).mpr ⟨y c, trivial, rfl⟩
      · intro hx
        choose y hy using fun c => (Submodule.Quotient.mk_eq_zero _).mp (congrFun hx c)
        exact ⟨y, trivial, funext fun c => (hy c).2⟩
    exact (((Submodule.quotEquivOfEq _ _ hker).trans
      (φ.quotKerEquivOfSurjective hφ)).isWeaklyRegular_congr rs).mpr (ih fun c => (h c).2)

end Modules

/-! ### Linear forms on the polynomial ring of a face -/

open MvPolynomial

variable {ι : Type*} [Fintype ι] {d : ℕ} {R : Type*} [CommRing R]

/-- The linear forms with coefficient matrix `Θ`, as a list. -/
noncomputable def formList (Θ : Matrix (Fin d) ι R) : List (MvPolynomial ι R) :=
  (List.finRange d).map Θ.toMvPolynomial

theorem length_formList (Θ : Matrix (Fin d) ι R) : (formList Θ).length = d := by
  rw [formList, List.length_map, List.length_finRange]

theorem take_formList (Θ : Matrix (Fin d) ι R) {s : ℕ} (hs : s ≤ d) :
    (formList Θ).take s = formList (Θ.submatrix (Fin.castLE hs) id) := by
  refine List.ext_getElem ?_ fun i h1 h2 => ?_
  · rw [List.length_take, length_formList, length_formList, min_eq_left hs]
  · rw [List.getElem_take]
    simp only [formList, List.getElem_map, List.getElem_finRange]
    rfl

variable [DecidableEq ι]

/-- If the restrictions of `|σ|` linear forms to `σ` are a basis of the linear forms on `σ`, the
forms are a weakly regular sequence on the polynomial ring of `σ`, a quotient of the polynomial ring
on all vertices. -/
theorem isWeaklyRegular_quotient_ker_toFace {Θ : Matrix (Fin d) ι R} {σ : Finset ι}
    (hσ : SpansFace Θ σ) (hd : σ.card = d) :
    IsWeaklyRegular (MvPolynomial ι R ⧸ RingHom.ker (toFace R σ)) (formList Θ) := by
  let e := RingEquiv.ofBijective _ (bijective_aeval_faceForms hσ hd)
  let q := RingHom.quotientKerEquivOfSurjective (f := (toFace R σ).toRingHom) (toFace_surjective σ)
  have h := isWeaklyRegular_map_X (R := R) (List.finRange d) (List.nodup_finRange d)
  refine ((q.trans e.symm).toAddEquiv.isWeaklyRegular_congr ?_).mpr h
  rw [formList, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  rintro i - x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change e.symm (q (Θ.toMvPolynomial i • Ideal.Quotient.mk _ p)) = X i * e.symm (q _)
  rw [e.symm_apply_eq, map_mul, e.apply_symm_apply]
  change toFace R σ (Θ.toMvPolynomial i * p) = _ * toFace R σ p
  rw [map_mul, toFace_toMvPolynomial]
  congr 1
  exact (aeval_X _ i).symm

end TopComb.FaceRing
