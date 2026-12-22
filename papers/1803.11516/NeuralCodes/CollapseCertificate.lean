module

public import NeuralCodes.Decide

/-!
# Short certificates for collapsibility

For the certificate direction of Lemma 5.17, the input lists all nonempty faces. A certificate
names the two faces of each free pair by their indices in the original list. The verifier scans
the surviving rows once per pair. It allows repeated rows, and it checks the final vertex
without looking for a further move.

The counter charges one test for a subset or equality comparison of faces or a singleton test.
The bound on the number of these tests is quadratic in the input list length even for
a rejected certificate. The cost of an individual test depends on the face encoding.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace NeuralCodes.CollapseCert

variable {ι : Type*}

/-- Each index refers to the original input list. -/
abbrev Steps (L : List (Finset ι)) := List (Fin L.length × Fin L.length)

variable [DecidableEq ι]

/-- The flags record the presence of each proposed face and the absence of any other
coface of the lower one. The remaining rows omit all cofaces of the lower face. -/
structure Scan (ι : Type*) where
  lower : Bool
  upper : Bool
  valid : Bool
  rest : List (Finset ι)
  tests : ℕ

/-- Test both equalities and the subset condition at each row. -/
def scan (σ τ : Finset ι) : List (Finset ι) → Scan ι
  | [] => ⟨false, false, true, [], 0⟩
  | ω :: F =>
    let r := scan σ τ F
    let a := decide (ω = σ)
    let b := decide (ω = τ)
    let c := decide (σ ⊆ ω)
    ⟨a || r.lower, b || r.upper, (!c || a || b) && r.valid,
      if c then r.rest else ω :: r.rest, r.tests + 3⟩

/-- Combine the scan with the two tests for strict inclusion. -/
def free (σ τ : Finset ι) (r : Scan ι) : Bool :=
  let sub := decide (σ ⊆ τ)
  let diff := decide (σ ≠ τ)
  sub && diff && r.lower && r.upper && r.valid

/-- Compare each row with a specified row. -/
def same (σ : Finset ι) : List (Finset ι) → Bool × ℕ
  | [] => (true, 0)
  | ω :: F =>
    let r := same σ F
    (decide (ω = σ) && r.1, r.2 + 1)

/-- Check that all surviving rows represent one and the same vertex. -/
def finish : List (Finset ι) → Bool × ℕ
  | [] => (false, 0)
  | σ :: F =>
    let r := same σ F
    (decide (σ.card = 1) && r.1, r.2 + 1)

/-- The first list contains the original rows, the second the surviving rows. -/
def run (L : List (Finset ι)) : List (Finset ι) → Steps L → Bool × ℕ
  | F, [] => finish F
  | F, (i, j) :: s =>
    let σ := L.get i
    let τ := L.get j
    let r := scan σ τ F
    if free σ τ r then
      let next := run L r.rest s
      (next.1, r.tests + 2 + next.2)
    else (false, r.tests + 2)

/-- Check a sequence of free pairs. The first component records acceptance and the second
counts face comparisons. -/
def verify (L : List (Finset ι)) (s : Steps L) : Bool × ℕ := run L L s

private theorem scan_spec (σ τ : Finset ι) (F : List (Finset ι)) :
    ((scan σ τ F).lower = true ↔ σ ∈ F) ∧
    ((scan σ τ F).upper = true ↔ τ ∈ F) ∧
    ((scan σ τ F).valid = true ↔ ∀ ω ∈ F, σ ⊆ ω → ω = σ ∨ ω = τ) ∧
    (scan σ τ F).rest = F.filter (fun ω => decide (¬ σ ⊆ ω)) ∧
    (scan σ τ F).tests = 3 * F.length := by
  induction F with
  | nil => simp [scan]
  | cons ω F ih =>
    obtain ⟨hl, hu, hv, hr, ht⟩ := ih
    simp only [List.forall_mem_cons]
    simp only [scan, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, hl, hu, hv, hr, ht,
      List.mem_cons, List.length_cons, Nat.mul_add, Nat.mul_one,
      List.filter_cons]
    by_cases h : σ ⊆ ω <;> simp [h, eq_comm]

private theorem free_iff {σ τ : Finset ι} {F : List (Finset ι)} :
    free σ τ (scan σ τ F) = true ↔ σ ∈ F ∧ τ ∈ F ∧ IsFreeIn F.toFinset σ τ := by
  obtain ⟨hl, hu, hv, -, -⟩ := scan_spec σ τ F
  simp only [free, Bool.and_eq_true, decide_eq_true_eq, hl, hu, hv, IsFreeIn,
    Finset.ssubset_iff_subset_ne, List.mem_toFinset]
  tauto

private theorem same_spec (σ : Finset ι) (F : List (Finset ι)) :
    ((same σ F).1 = true ↔ ∀ ω ∈ F, ω = σ) ∧ (same σ F).2 = F.length := by
  induction F with
  | nil => simp [same]
  | cons ω F ih => simp [same, ih.1, ih.2]

private theorem finish_spec (F : List (Finset ι)) :
    ((finish F).1 = true ↔ IsPointFaces F.toFinset) ∧ (finish F).2 = F.length := by
  cases F with
  | nil => simp [finish, IsPointFaces]
  | cons σ F =>
    obtain ⟨h, h'⟩ := same_spec σ F
    simp only [finish, Bool.and_eq_true, decide_eq_true_eq, h, h', List.length_cons,
      and_true, IsPointFaces, List.mem_toFinset]
    constructor
    · rintro ⟨hc, hall⟩
      refine ⟨σ, List.mem_cons_self, ?_, hc⟩
      ext ω
      simp only [List.mem_toFinset, List.mem_cons, mem_singleton]
      exact or_iff_left_of_imp (hall ω)
    · rintro ⟨ω, -, hω, hc⟩
      have hs : σ = ω := mem_singleton.mp (hω ▸ List.mem_toFinset.mpr List.mem_cons_self)
      subst ω
      exact ⟨hc, fun τ hτ =>
        mem_singleton.mp (hω ▸ List.mem_toFinset.mpr (List.mem_cons_of_mem _ hτ))⟩

private theorem length_lt {σ τ : Finset ι} {F : List (Finset ι)}
    (h : free σ τ (scan σ τ F) = true) : (scan σ τ F).rest.length < F.length := by
  rw [(scan_spec σ τ F).2.2.2.1]
  by_contra! hle
  have hs := (free_iff.mp h).1
  rw [← List.filter_sublist.eq_of_length_le hle] at hs
  exact (of_decide_eq_true (List.mem_filter.mp hs).2) Subset.rfl

private theorem tests_le (L F : List (Finset ι)) (s : Steps L) :
    (run L F s).2 ≤ (3 * F.length + 2) * (F.length + 1) := by
  induction s generalizing F with
  | nil =>
    rw [run, (finish_spec F).2, Nat.mul_succ]
    omega
  | cons p s ih =>
    obtain ⟨i, j⟩ := p
    let σ := L.get i
    let τ := L.get j
    let r := scan σ τ F
    have ht : r.tests = 3 * F.length := (scan_spec _ _ _).2.2.2.2
    rw [run, Nat.mul_succ]
    split
    · rename_i h
      have hlen : r.rest.length + 1 ≤ F.length := length_lt h
      have ht' := (ih r.rest).trans
        (Nat.mul_le_mul (show 3 * r.rest.length + 2 ≤ 3 * F.length + 2 by omega) hlen)
      change r.tests + 2 + (run L r.rest s).2 ≤ _
      omega
    · change r.tests + 2 ≤ _
      omega

/-- The face-comparison bound applies to every certificate, including those rejected by
the verifier. -/
theorem verify_tests_le (L : List (Finset ι)) (s : Steps L) :
    (verify L s).2 ≤ (3 * L.length + 2) * (L.length + 1) :=
  tests_le L L s

variable {K : PreAbstractSimplicialComplex ι} {F L : List (Finset ι)} {σ τ : Finset ι}

private theorem free_iff_isFreePair (hF : ∀ ω, ω ∈ K ↔ ω ∈ F) :
    free σ τ (scan σ τ F) = true ↔ IsFreePair K σ τ := by
  rw [free_iff, isFreePair_iff_isFreeIn
    (F := F.toFinset) (fun ω => (hF ω).trans List.mem_toFinset.symm)]
  simp only [List.mem_toFinset]

private theorem rest_deletion (hF : ∀ ω, ω ∈ K ↔ ω ∈ F) (σ τ ω : Finset ι) :
    ω ∈ deletion K σ ↔ ω ∈ (scan σ τ F).rest := by
  rw [(scan_spec σ τ F).2.2.2.1, List.mem_filter, decide_eq_true_eq, mem_deletion, hF]

private theorem card_rest (hF : ∀ ω, ω ∈ K ↔ ω ∈ F) (hp : IsFreePair K σ τ) :
    (scan σ τ F).rest.toFinset.card + 2 = F.toFinset.card := by
  have eq : (scan σ τ F).rest.toFinset = F.toFinset \ {σ, τ} := by
    ext ω
    rw [List.mem_toFinset, ← rest_deletion hF, mem_deletion, mem_deletion_of_isFreePair K hp,
      hF, Finset.mem_sdiff, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
  have sub : ({σ, τ} : Finset (Finset ι)) ⊆ F.toFinset :=
    Finset.insert_subset (List.mem_toFinset.mpr ((hF σ).mp hp.lower_mem))
      (Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr ((hF τ).mp hp.upper_mem)))
  rw [eq, ← Finset.card_pair hp.lower_ssubset_upper.ne, Finset.card_sdiff_add_card_eq_card sub]

private theorem run_cons (L F : List (Finset ι)) (i j : Fin L.length) (s : Steps L) :
    (run L F ((i, j) :: s)).1 = true ↔
      free (L.get i) (L.get j) (scan (L.get i) (L.get j) F) = true ∧
      (run L (scan (L.get i) (L.get j) F).rest s).1 = true := by
  rw [run]
  split <;> simp_all

private theorem sound {s : Steps L} (hF : ∀ ω, ω ∈ K ↔ ω ∈ F)
    (h : (run L F s).1 = true) :
    Collapsible K ∧ 2 * s.length + 1 = F.toFinset.card := by
  induction s generalizing K F with
  | nil =>
    have hf := (finish_spec F).1.mp h
    obtain ⟨v, rfl⟩ := (isPointFaces_iff (K := K)
      (fun ω => (hF ω).trans List.mem_toFinset.symm)).mp hf
    obtain ⟨_, -, eq, -⟩ := hf
    exact ⟨Collapsible.point v, by simp [eq]⟩
  | cons p s ih =>
    obtain ⟨i, j⟩ := p
    obtain ⟨hp, hr⟩ := (run_cons _ _ _ _ _).mp h
    have hp' := (free_iff_isFreePair hF).mp hp
    obtain ⟨hc, hn⟩ := ih (rest_deletion hF _ _) hr
    refine ⟨Collapsible.of_elementaryCollapsesTo
      (ElementaryCollapsesTo.of_isFreePair hp' rfl) hc, ?_⟩
    rw [List.length_cons, ← card_rest hF hp', ← hn]
    omega

private theorem complete {K : PreAbstractSimplicialComplex ι} {F : List (Finset ι)}
    (hF : ∀ ω, ω ∈ K ↔ ω ∈ F) (hFL : F ⊆ L) (h : Collapsible K) :
    ∃ s : Steps L, (run L F s).1 = true := by
  obtain ⟨v, hv⟩ := collapsible_iff.mp h
  rcases hv.eq_or_exists_head with rfl | ⟨P, hKP, hPv⟩
  · refine ⟨[], (finish_spec F).1.mpr ?_⟩
    exact (isPointFaces_iff (K := point v) (fun ω =>
      (hF ω).trans List.mem_toFinset.symm)).mpr ⟨v, rfl⟩
  · obtain ⟨σ, τ, hp, -, hmem⟩ := hKP.exists_pair
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hFL ((hF σ).mp hp.lower_mem))
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp (hFL ((hF τ).mp hp.upper_mem))
    have hP : ∀ ω, ω ∈ P ↔ ω ∈ (scan σ τ F).rest := by
      intro ω
      rw [hmem, ← mem_deletion_of_isFreePair K hp, ← rest_deletion hF, mem_deletion]
    have hPL : (scan σ τ F).rest ⊆ L := fun ω hω =>
      hFL ((hF ω).mp (hKP.le ((hP ω).mpr hω)))
    obtain ⟨s, hs⟩ := complete hP hPL (collapsible_iff.mpr ⟨v, hPv⟩)
    refine ⟨(i, j) :: s, ?_⟩
    rw [run_cons, hi, hj, free_iff_isFreePair hF]
    exact ⟨hp, hs⟩
termination_by F.length
decreasing_by exact length_lt ((free_iff_isFreePair hF).mpr hp)

/-- An accepted certificate removes two distinct faces at each step and ends with exactly one
vertex. Its indices are bounded by construction. -/
theorem verify_sound {s : Steps L} (hL : ∀ ω, ω ∈ K ↔ ω ∈ L) (h : (verify L s).1 = true) :
    Collapsible K ∧ 2 * s.length + 1 = L.toFinset.card ∧ 2 * s.length + 1 ≤ L.length := by
  obtain ⟨hc, hn⟩ := sound hL (s := s) h
  exact ⟨hc, hn, hn.le.trans L.toFinset_card_le⟩

/-- Every collapse to a point admits a certificate using indices in the given face list. -/
theorem collapsible_iff_certificate (hL : ∀ ω, ω ∈ K ↔ ω ∈ L) :
    Collapsible K ↔ ∃ s : Steps L, (verify L s).1 = true :=
  ⟨complete hL (List.Subset.refl L), fun ⟨_, h⟩ => (verify_sound hL h).1⟩

/-- **Lemma 5.17, certificates.** On an explicit face list, collapsibility in Definition 5.1
admits a certificate of bounded length with quadratic verification cost in face comparisons. -/
theorem paperCollapsible_iff_certificate [Finite ι] (hL : ∀ ω, ω ∈ K ↔ ω ∈ L) :
    PaperCollapsible K ↔ ∃ s : Steps L, (verify L s).1 = true ∧
      2 * s.length + 1 = L.toFinset.card ∧ 2 * s.length + 1 ≤ L.length ∧
      (verify L s).2 ≤ (3 * L.length + 2) * (L.length + 1) := by
  rw [proposition_B_2, collapsible_iff_certificate hL]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨-, heq, hle⟩ := verify_sound hL hs
    exact ⟨s, hs, heq, hle, verify_tests_le _ _⟩
  · rintro ⟨s, hs, -⟩
    exact ⟨s, hs⟩

end NeuralCodes.CollapseCert
