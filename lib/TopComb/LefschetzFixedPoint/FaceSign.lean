module

public import TopComb.PosetHomology.HopfTrace
public import Mathlib.GroupTheory.Perm.Sign

/-!
# The sign of a vertex map on a face

Let `f` be a map of the vertices of a simplicial complex and `s` a finite set of vertices. If
`f(s) = s`, then `f` permutes `s`, and `TopComb.faceSign f s` is the sign `±1` of this permutation:
it is `1` if `f` preserves the orientation of the face `s` and `-1` if `f` reverses it. If
`f(s) ≠ s`, then `TopComb.faceSign f s = 0`.

* `TopComb.faceSign_of_forall_eq`: the sign is `1` if `f` fixes all elements of `s`;
* `TopComb.SetChain.chainMap_single_apply_self`: the sign is the coefficient of the face `s` in its
  image under the chain map of `f`, for every order of the vertices;
* `TopComb.traceOn_chainMap_eq_sum_faceSign`: so the trace of `f` on the chains is the sum of the
  signs.
-/

@[expose] public section

noncomputable section

open Finset Finsupp

namespace TopComb

/-! ### The sign -/

section Sign

variable {ι : Type*} (f : ι → ι) (s : Finset ι)

/-- The permutation of a finite set `s` with `f(s) = s` that is given by `f`. -/
def facePerm (h : Set.BijOn f s s) : Equiv.Perm s :=
  Equiv.ofBijective (fun x => ⟨f x, h.mapsTo x.2⟩)
    ⟨fun x y hxy => Subtype.ext (h.injOn x.2 y.2 (congrArg Subtype.val hxy)), fun y => by
      obtain ⟨x, hx, hxy⟩ := h.surjOn y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

open Classical in
/-- **The sign of a vertex map on a face**: if `f(s) = s`, the sign of the permutation of `s` that
is given by `f`, and `0` otherwise. -/
def faceSign : ℤ := if h : Set.BijOn f s s then Equiv.Perm.sign (facePerm f s h) else 0

variable {f s}

theorem coe_facePerm (h : Set.BijOn f s s) (x : s) : (facePerm f s h x : ι) = f x := rfl

theorem faceSign_eq_sign [DecidableEq ι] (h : Set.BijOn f s s) :
    faceSign f s = Equiv.Perm.sign (facePerm f s h) := by
  rw [faceSign, dite_eq_left h]
  congr!

theorem faceSign_of_not_bijOn (h : ¬ Set.BijOn f s s) : faceSign f s = 0 := by
  rw [faceSign, dite_eq_right h]

/-- A map of a finite set onto itself is bijective. -/
theorem bijOn_iff_image_eq [DecidableEq ι] : Set.BijOn f s s ↔ s.image f = s := by
  constructor
  · intro h
    exact coe_injective (by rw [coe_image, h.image_eq])
  · intro h
    have hc : (f '' (s : Set ι)) = s := by rw [← coe_image, h]
    exact ⟨fun x hx => hc.subset ⟨x, hx, rfl⟩, card_image_iff.1 (congrArg card h), hc.superset⟩

theorem faceSign_of_image_ne [DecidableEq ι] (h : s.image f ≠ s) : faceSign f s = 0 :=
  faceSign_of_not_bijOn fun h' => h (bijOn_iff_image_eq.1 h')

/-- The sign is `1` if `f` fixes all elements of the face. -/
theorem faceSign_of_forall_eq (h : ∀ v ∈ s, f v = v) : faceSign f s = 1 := by
  classical
  have hs : Set.BijOn f s s := (Set.bijOn_id _).congr fun v hv => (h v hv).symm
  rw [faceSign_eq_sign hs, show facePerm f s hs = 1 from
    Equiv.ext fun x => Subtype.ext (h x x.2), Equiv.Perm.sign_one]
  rfl

@[simp]
theorem faceSign_empty : faceSign f ∅ = 1 := faceSign_of_forall_eq (by simp)

@[simp]
theorem faceSign_id : faceSign id s = 1 := faceSign_of_forall_eq fun _ _ => rfl

end Sign

/-! ### The coefficients of the chain map -/

namespace SetChain

variable (R : Type*) [CommRing R]

/-- A permutation of the vertices maps the face of all vertices to its multiple by the sign. -/
theorem chainMap_perm_single_univ {β : Type*} [LinearOrder β] [Fintype β] (π : Equiv.Perm β) :
    chainMap R π (single univ 1) = ((Equiv.Perm.sign π : ℤ) : R) • single univ (1 : R) := by
  -- the coefficient is multiplicative
  let c : Equiv.Perm β → R := fun π => chainMap R π (single univ 1) univ
  have hc (π : Equiv.Perm β) : chainMap R π (single univ 1) = c π • single univ (1 : R) := by
    have h : (((univ : Finset β).sort (· ≤ ·)).map π).toFinset = univ := by
      refine eq_univ_iff_forall.2 fun x => ?_
      simpa using ⟨π.symm x, π.apply_symm_apply x⟩
    simp only [c, chainMap_single, one_smul]
    conv_lhs => rw [oriented_eq_smul, h]
  have hmul (π ρ : Equiv.Perm β) : c (π * ρ) = c π * c ρ := by
    have h : c (π * ρ) = chainMap R π (chainMap R ρ (single univ 1)) univ := by
      rw [chainMap_comp]
      rfl
    rw [h, hc, map_smul, hc, smul_smul, Finsupp.smul_apply, single_eq_same, smul_eq_mul, mul_one,
      mul_comm]
  have hone : c 1 = 1 := by
    change chainMap R id (single univ 1) univ = 1
    rw [chainMap_id, single_eq_same]
  -- transpositions
  have hswap : ∀ x y : β, x ≠ y → c (Equiv.swap x y) = -1 := by
    intro x y hxy
    obtain ⟨a, b, l, hl⟩ : ∃ a b l, (univ : Finset β).sort (· ≤ ·) = a :: b :: l := by
      have hlen : 2 ≤ ((univ : Finset β).sort (· ≤ ·)).length := by
        rw [length_sort, ← card_pair hxy]
        exact card_le_card (subset_univ _)
      match h : (univ : Finset β).sort (· ≤ ·) with
      | [] => rw [h] at hlen; exact absurd hlen (by simp)
      | [_] => rw [h] at hlen; exact absurd hlen (by simp)
      | a :: b :: l => exact ⟨a, b, l, rfl⟩
    have hnd := (univ : Finset β).sort_nodup (· ≤ ·)
    rw [hl, List.nodup_cons, List.nodup_cons] at hnd
    have hab : a ≠ b := fun h => hnd.1 (h ▸ List.mem_cons_self)
    have h₁ : c (Equiv.swap a b) = -1 := by
      have h₀ : l.map (Equiv.swap a b) = l := by
        refine (List.map_congr_left (g := id) fun z hz => ?_).trans (List.map_id l)
        refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
        · rintro rfl
          exact hnd.1 (List.mem_cons_of_mem _ hz)
        · rintro rfl
          exact hnd.2.1 hz
      have h₂ : (a :: b :: l).map (Equiv.swap a b) = [] ++ b :: a :: l := by
        rw [List.map_cons, List.map_cons, Equiv.swap_apply_left, Equiv.swap_apply_right, h₀,
          List.nil_append]
      have h₃ : oriented R (a :: b :: l) = single univ 1 := by
        rw [← hl, oriented_sort]
      change chainMap R (Equiv.swap a b) (single univ 1) univ = -1
      rw [chainMap_single, one_smul, hl, h₂, oriented_swap, List.nil_append, h₃, Finsupp.neg_apply,
        single_eq_same]
    obtain ⟨g, hg⟩ := isConj_iff.1 (Equiv.Perm.isConj_swap hab hxy)
    rw [← hg, hmul, hmul, mul_right_comm, ← hmul, mul_inv_cancel, hone, one_mul, h₁]
  rw [hc]
  congr 1
  induction π using Equiv.Perm.swap_induction_on with
  | one => simp [hone]
  | swap_mul π x y hxy ih =>
    rw [hmul, hswap x y hxy, ih, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy]
    push_cast
    rfl

variable {ι : Type*} [LinearOrder ι]

/-- **The coefficient of a face in its image** under the chain map of a vertex map `f` is the sign
of `f` on this face. -/
theorem chainMap_single_apply_self (f : ι → ι) (s : Finset ι) :
    chainMap R f (single s 1) s = (faceSign f s : R) := by
  by_cases h : Set.BijOn f s s
  · -- the inclusion of `s` is increasing
    have hval : chainMap R (Subtype.val : s → ι) (single univ 1) = single s 1 := by
      rw [chainMap_single, one_smul, oriented_of_pairwise]
      · congr 1
        ext x
        simp
      · exact List.Pairwise.map _ (fun _ _ h => h) (sortedLT_sort _).pairwise
    have hcomp : f ∘ (Subtype.val : s → ι) = Subtype.val ∘ facePerm f s h := rfl
    rw [← hval, chainMap_comp, hcomp, ← chainMap_comp, chainMap_perm_single_univ, map_smul, hval,
      Finsupp.smul_apply, single_eq_same, smul_eq_mul, mul_one, faceSign_eq_sign h]
    congr!
  · rw [faceSign_of_not_bijOn h, Int.cast_zero, chainMap_single, one_smul]
    refine oriented_apply_of_ne R fun h' => h (bijOn_iff_image_eq.2 (h'.trans ?_).symm)
    ext x
    simp

end SetChain

open SetChain

/-- The trace of an endomorphism on the chains with a finite set of basis faces is the sum of the
diagonal coefficients. -/
theorem traceOn_supported_eq_sum {ι : Type*} {k : Type*} [Field k]
    (φ : (Finset ι →₀ k) →ₗ[k] (Finset ι →₀ k)) {A : Set (Finset ι)} (hA : A.Finite)
    (h : ∀ c ∈ Finsupp.supported k k A, φ c ∈ Finsupp.supported k k A) :
    traceOn φ (Finsupp.supported k k A) h = ∑ s ∈ hA.toFinset, φ (single s 1) s := by
  classical
  have := hA.fintype
  let b : Module.Basis A k (Finsupp.supported k k A) := ⟨Finsupp.supportedEquivFinsupp _⟩
  have hb (s : A) : (b s : Finset ι →₀ k) = single s.1 1 :=
    Finsupp.supportedEquivFinsupp_symm_single (R := k) (M := k) A s 1
  rw [traceOn, LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
  refine sum_bij (fun s _ => s.1) (fun s _ => hA.mem_toFinset.2 s.2)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun s hs => ⟨⟨s, hA.mem_toFinset.1 hs⟩, mem_univ _, rfl⟩) fun s _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change φ (b s : Finset ι →₀ k) s.1 = _
  rw [hb]

/-- **The trace of a vertex map on the chains** is the sum of its signs on the faces. -/
theorem traceOn_chainMap_eq_sum_faceSign {ι : Type*} [LinearOrder ι] {k : Type*} [Field k]
    (f : ι → ι) {A : Set (Finset ι)} (hA : A.Finite)
    (h : ∀ c ∈ Finsupp.supported k k A, chainMap k f c ∈ Finsupp.supported k k A) :
    traceOn (chainMap k f) (Finsupp.supported k k A) h = ∑ s ∈ hA.toFinset, (faceSign f s : k) := by
  rw [traceOn_supported_eq_sum _ hA]
  exact sum_congr rfl fun s _ => chainMap_single_apply_self k f s

end TopComb
