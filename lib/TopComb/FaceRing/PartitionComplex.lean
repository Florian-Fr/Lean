module

public import Mathlib.LinearAlgebra.Quotient.Pi
public import TauCeti.RingTheory.Regular.RegularSequence
public import TopComb.CohenMacaulay.Homology
public import TopComb.FaceRing.RegularSequence
public import TopComb.FaceRing.Shellable
public import TopComb.Simplicial.Homology.FlagVanishing

/-!
# The partition complex of a face ring

Let `K` be a finite complex and `σ` a face of `K` or the empty set. The face rings of the stars of
the faces that contain `σ`, with the signs of the simplicial coboundary, form a complex
`0 → k[st σ] → ∏_v k[st (σ ∪ v)] → ∏_{vw} k[st (σ ∪ vw)] → …`,
with products over the faces of the link of `σ`. In the part of a monomial `m` it is the augmented
cochain complex of a cone if the support of `m` is not contained in `σ`, and that of the link of `σ`
otherwise. So it is exact as far as the reduced homology of the link vanishes, and at the last place
the cohomology is a sum of copies of the polynomial ring of `σ`.

This shows, by descending induction on `|σ|`, that a sequence of `d` linear forms whose initial
segments of length `|σ|` restrict to bases of the linear forms on the faces `σ` is a regular sequence
on the face ring, if the links have reduced homology only in the top degree
(`TopComb.FaceRing.isWeaklyRegular_starIdeal`). For the theorem in terms of Cohen–Macaulay complexes
see `TopComb.FaceRing.Reisner`.

The complex appears in K. Adiprasito, G. Yashfe, *The partition complex: an invitation to
combinatorial commutative algebra*, Surveys in Combinatorics 2021, 1–41. The theorem is due to
G. A. Reisner, *Cohen–Macaulay quotients of polynomial rings*, Adv. Math. 21 (1976), 30–49.

The product over the faces `ρ` with `n` vertices of the link of `σ` is written as a quotient
`Cochain / vanishing σ n` of the module of all functions `Finset ι → k[x]`.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.SetChain RingTheory.Sequence

namespace TopComb.FaceRing

variable {ι : Type*} [LinearOrder ι]

/-! ### The coboundary on functions of finite sets -/

section Coboundary

variable {R : Type*} [CommRing R] {A : Type*} [CommRing A] [Algebra R A]
  {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

variable (R A M) in
/-- The simplicial coboundary on all functions of finite sets of vertices. -/
def cobdry : (Finset ι → M) →ₗ[A] (Finset ι → M) :=
  LinearMap.pi fun ρ => ∑ v ∈ ρ, algebraMap R A (sgn R ρ v) • LinearMap.proj (ρ.erase v)

theorem cobdry_apply (p : Finset ι → M) (ρ : Finset ι) :
    cobdry R A M p ρ = ∑ v ∈ ρ, sgn R ρ v • p (ρ.erase v) := by
  simp [cobdry]

/-- The coboundary is dual to the boundary of chains. -/
theorem linearCombination_cobdry (p : Finset ι → M) (c : Finset ι →₀ R) :
    Finsupp.linearCombination R (cobdry R A M p) c = Finsupp.linearCombination R p (bd R c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, map_add, hc, hd]
  | single ρ a =>
    rw [bd_single, map_smul, Finsupp.linearCombination_single, cobdry_apply, bdFace, map_sum]
    simp only [map_smul, Finsupp.linearCombination_single, one_smul]

theorem cobdry_cobdry (p : Finset ι → M) : cobdry R A M (cobdry R A M p) = 0 := by
  funext ρ
  have h : Finsupp.linearCombination R (cobdry R A M (cobdry R A M p)) (Finsupp.single ρ 1) = 0 := by
    rw [linearCombination_cobdry, linearCombination_cobdry, bd_bd, map_zero]
  rwa [Finsupp.linearCombination_single, one_smul] at h

/-- **Cochains on an acyclic set of faces.** Let `S` be closed under subsets, with vanishing reduced
homology of the chains on at most `n` vertices. There is a linear map that assigns to each cochain a
primitive, on the sets of `S` with `n` elements, of its values, if its coboundary vanishes on the
sets of `S` with `n + 1` elements. -/
theorem exists_primitive {S : Set (Finset ι)} (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) {n : ℕ}
    (hac : ∀ j ≤ n, Acyc R S j) (a : Finset ι → R)
    (ha : ∀ ρ ∈ S, ρ.card = n + 1 → cobdry R R R a ρ = 0) :
    ∃ b : Finset ι → R, (∀ ρ ∈ S, ρ.card = n → a ρ = cobdry R R R b ρ) ∧ (a = 0 → b = 0) := by
  obtain ⟨h, h1, h2, -⟩ := exists_contraction (R := R) (m := n + 1) hS
    fun j hj => hac j (Nat.lt_succ_iff.mp hj)
  refine ⟨fun η => Finsupp.linearCombination R a (h η), fun ρ hρ hn => ?_, ?_⟩
  · have h3 : Finsupp.linearCombination R a (bd R (h ρ)) = 0 := by
      rw [← linearCombination_cobdry (A := R), Finsupp.linearCombination_apply]
      refine Finset.sum_eq_zero fun τ hτ => ?_
      obtain ⟨hτS, hτn⟩ := (supp_iff R).mp (h1 ρ hρ (by omega)) τ (Finsupp.mem_support_iff.mp hτ)
      dsimp only
      rw [ha τ hτS (by omega), smul_zero]
    rw [h2 ρ hρ (by omega), map_sub, Finsupp.linearCombination_single, one_smul, sub_eq_zero] at h3
    rw [h3, cobdry_apply, bdFace, map_sum, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_smul, map_smul, Finsupp.linearCombination_single, one_smul]
  · rintro rfl
    funext η
    simp

end Coboundary

/-! ### The face rings of stars -/

section Star

variable {ι : Type*} [DecidableEq ι] (R : Type*) [CommRing R] (K : PreAbstractSimplicialComplex ι)

/-- The ideal of the polynomials without monomials whose support is a face of the star of `τ`. -/
noncomputable def starIdeal (τ : Finset ι) : Ideal (MvPolynomial ι R) :=
  stanleyReisnerIdeal R
    ⟨{S : Set ι | S ∪ τ ∈ K.faceIdeal}, fun _ _ h hS =>
      K.faceIdeal.lower (Set.union_subset_union_left _ h) hS⟩

variable {R K}

theorem mem_starIdeal_iff {τ : Finset ι} {p : MvPolynomial ι R} :
    p ∈ starIdeal R K τ ↔ ∀ m : ι →₀ ℕ, m.support ∪ τ ∈ augFaces K → p.coeff m = 0 := by
  rw [starIdeal, MvPolynomial.mem_stanleyReisnerIdeal_iff]
  have h : ∀ m : ι →₀ ℕ, ((m.support : Set ι) ∈ (⟨{S : Set ι | S ∪ τ ∈ K.faceIdeal}, fun _ _ h hS =>
      K.faceIdeal.lower (Set.union_subset_union_left _ h) hS⟩ : LowerSet (Set ι))) ↔
      m.support ∪ τ ∈ augFaces K := by
    intro m
    change (m.support : Set ι) ∪ τ ∈ K.faceIdeal ↔ _
    rw [← Finset.coe_union, coe_mem_faceIdeal_iff]
    rfl
  constructor
  · intro hp m hm
    by_contra h0
    exact hp m (mem_support_iff.mpr h0) ((h m).mpr hm)
  · intro hp m hm hmem
    exact mem_support_iff.mp hm (hp m ((h m).mp hmem))

omit [DecidableEq ι] in
theorem starIdeal_empty : starIdeal R K ∅ = stanleyReisnerIdeal R K.faceIdeal := by
  rw [starIdeal]
  congr 1
  ext S
  change S ∪ ((∅ : Finset ι) : Set ι) ∈ K.faceIdeal ↔ _
  rw [Finset.coe_empty, Set.union_empty]
  rfl

end Star

/-! ### The modules of the complex -/

variable [Fintype ι] {R : Type*} [CommRing R] {K : PreAbstractSimplicialComplex ι}

variable (R K) in
/-- The functions `Finset ι → k[x]` that vanish in the face rings `k[st (ρ ∪ σ)]` for the faces `ρ`
of the link of `σ` with `n` vertices. -/
noncomputable def vanishing (σ : Finset ι) (n : ℕ) :
    Submodule (MvPolynomial ι R) (Finset ι → MvPolynomial ι R) :=
  Submodule.pi Set.univ fun ρ => open scoped Classical in
    if Disjoint ρ σ ∧ ρ.card = n then starIdeal R K (ρ ∪ σ) else ⊤

omit [Fintype ι] in
theorem mem_vanishing_iff {σ : Finset ι} {n : ℕ} {p : Finset ι → MvPolynomial ι R} :
    p ∈ vanishing R K σ n ↔ ∀ ρ : Finset ι, Disjoint ρ σ → ρ.card = n → ∀ m : ι →₀ ℕ,
      m.support ∪ (ρ ∪ σ) ∈ augFaces K → (p ρ).coeff m = 0 := by
  classical
  rw [vanishing, Submodule.mem_pi]
  constructor
  · intro h ρ h1 h2
    have := h ρ (Set.mem_univ ρ)
    rw [ite_eq_left ⟨h1, h2⟩] at this
    exact mem_starIdeal_iff.mp this
  · intro h ρ _
    split_ifs with hc
    · exact mem_starIdeal_iff.mpr (h ρ hc.1 hc.2)
    · exact Submodule.mem_top

/-- The coboundaries of the complex, as a submodule of all functions. -/
noncomputable def coboundaries (R : Type*) [CommRing R] (K : PreAbstractSimplicialComplex ι)
    (σ : Finset ι) (n : ℕ) : Submodule (MvPolynomial ι R) (Finset ι → MvPolynomial ι R) :=
  LinearMap.range (cobdry R (MvPolynomial ι R) (MvPolynomial ι R)) ⊔ vanishing R K σ n

omit [Fintype ι] in
theorem coeff_cobdry (p : Finset ι → MvPolynomial ι R) (ρ : Finset ι) (m : ι →₀ ℕ) :
    (cobdry R (MvPolynomial ι R) (MvPolynomial ι R) p ρ).coeff m =
      cobdry R R R (fun η => (p η).coeff m) ρ := by
  rw [cobdry_apply, cobdry_apply, coeff_sum]
  exact Finset.sum_congr rfl fun v _ => by rw [coeff_smul]

omit [Fintype ι] in
/-- The coboundary of a function that vanishes in degree `n` vanishes in degree `n + 1`. -/
theorem cobdry_mem_vanishing {σ : Finset ι} {n : ℕ} {p : Finset ι → MvPolynomial ι R}
    (hp : p ∈ vanishing R K σ n) :
    cobdry R (MvPolynomial ι R) (MvPolynomial ι R) p ∈ vanishing R K σ (n + 1) := by
  rw [mem_vanishing_iff] at hp ⊢
  intro ρ h1 h2 m hm
  rw [coeff_cobdry, cobdry_apply]
  refine Finset.sum_eq_zero fun v hv => ?_
  rw [hp (ρ.erase v) (h1.mono_left (Finset.erase_subset v ρ))
    (by rw [Finset.card_erase_of_mem hv, h2]; rfl) m (augFaces_down _ hm _
      (Finset.union_subset_union_right (Finset.union_subset_union_left (Finset.erase_subset v ρ)))),
    smul_zero]

/-- A function is a coboundary if it is a coboundary in the part of each monomial. -/
theorem mem_coboundaries_of_forall {σ : Finset ι} {n : ℕ} {p : Finset ι → MvPolynomial ι R}
    (h : ∀ m : ι →₀ ℕ, ∃ b : Finset ι → R,
      (∀ ρ : Finset ι, Disjoint ρ σ → ρ.card = n → m.support ∪ (ρ ∪ σ) ∈ augFaces K →
        (p ρ).coeff m = cobdry R R R b ρ) ∧ ((fun ρ => (p ρ).coeff m) = 0 → b = 0)) :
    p ∈ coboundaries R K σ n := by
  classical
  choose b hb hb0 using h
  set T : Finset (ι →₀ ℕ) := Finset.univ.biUnion fun ρ => (p ρ).support with hT
  let q : Finset ι → MvPolynomial ι R := fun η => ∑ m ∈ T, monomial m (b m η)
  have hq : ∀ m η, (q η).coeff m = b m η := by
    intro m η
    simp only [q, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · have : (fun ρ => (p ρ).coeff m) = 0 := funext fun ρ => by
        by_contra h0
        exact hm (Finset.mem_biUnion.mpr ⟨ρ, Finset.mem_univ ρ, mem_support_iff.mpr h0⟩)
      rw [hb0 m this]
      rfl
  refine Submodule.mem_sup.mpr ⟨_, ⟨q, rfl⟩, p - cobdry R _ _ q, ?_, add_sub_cancel _ _⟩
  rw [mem_vanishing_iff]
  intro ρ h1 h2 m hm
  rw [Pi.sub_apply, coeff_sub, coeff_cobdry, hb m ρ h1 h2 hm, sub_eq_zero]
  simp only [hq]

/-! ### Exactness -/

/-- The faces `ρ` of the link of `σ` for which `ρ ∪ σ ∪ T` is a face. For `T = ∅` this is the link
`TopComb.Leray.link (augFaces K) σ`. -/
def linkFaces (K : PreAbstractSimplicialComplex ι) (σ T : Finset ι) : Set (Finset ι) :=
  {ρ | Disjoint ρ σ ∧ T ∪ (ρ ∪ σ) ∈ augFaces K}

omit [Fintype ι] in
theorem linkFaces_down (σ T : Finset ι) :
    ∀ s ∈ linkFaces K σ T, ∀ t ⊆ s, t ∈ linkFaces K σ T := fun _ hs _ ht =>
  ⟨hs.1.mono_left ht, augFaces_down _ hs.2 _
    (Finset.union_subset_union_right (Finset.union_subset_union_left ht))⟩

/-- The complex is acyclic in the part of a monomial whose support is not contained in `σ`, and has
the homology of the link of `σ` otherwise. -/
theorem acyc_linkFaces {σ : Finset ι} (T : Finset ι) {n : ℕ}
    (hac : T ⊆ σ → ∀ j ≤ n, Acyc R (linkFaces K σ ∅) j) :
    ∀ j ≤ n, Acyc R (linkFaces K σ T) j := by
  intro j hj
  by_cases hT : T ⊆ σ
  · have : linkFaces K σ T = linkFaces K σ ∅ := by
      ext ρ
      change _ ∧ T ∪ (ρ ∪ σ) ∈ _ ↔ _ ∧ ∅ ∪ (ρ ∪ σ) ∈ _
      rw [Finset.empty_union, Finset.union_eq_right.mpr (hT.trans Finset.subset_union_right)]
    rw [this]
    exact hac hT j hj
  · obtain ⟨v, hvT, hvσ⟩ := Finset.not_subset.mp hT
    refine acyc_of_cone R (v := v) (fun ρ hρ => ?_) j
    refine show Disjoint _ _ ∧ _ from And.intro ?_ ?_
    · exact Finset.disjoint_insert_left.mpr ⟨hvσ, hρ.1⟩
    · have : T ∪ (insert v ρ ∪ σ) = T ∪ (ρ ∪ σ) := by
        rw [Finset.insert_union, Finset.union_insert, Finset.insert_eq_of_mem
          (Finset.mem_union_left _ hvT)]
      rw [this]
      exact hρ.2

/-- **Exactness of the partition complex** in the degrees in which the homology of the link of `σ`
vanishes. -/
theorem mem_coboundaries_of_cobdry_mem {σ : Finset ι} {n : ℕ}
    (hac : ∀ j ≤ n, Acyc R (linkFaces K σ ∅) j) {p : Finset ι → MvPolynomial ι R}
    (hp : cobdry R (MvPolynomial ι R) (MvPolynomial ι R) p ∈ vanishing R K σ (n + 1)) :
    p ∈ coboundaries R K σ n := by
  refine mem_coboundaries_of_forall fun m => ?_
  obtain ⟨b, hb, hb0⟩ := exists_primitive (linkFaces_down σ m.support)
    (acyc_linkFaces m.support fun _ => hac) (fun ρ => (p ρ).coeff m) (fun ρ hρ hn => by
      rw [← coeff_cobdry]
      exact mem_vanishing_iff.mp hp ρ hρ.1 hn m hρ.2)
  exact ⟨b, fun ρ h1 h2 h3 => hb ρ ⟨h1, h3⟩ h2, hb0⟩

/-! ### Regular sequences -/

/-- A sequence that is weakly regular on the face rings of the stars of the faces that contain `σ`
and `n` more vertices is weakly regular on their product. -/
theorem isWeaklyRegular_quotient_vanishing {σ : Finset ι} {n : ℕ} {rs : List (MvPolynomial ι R)}
    (h : ∀ τ ∈ augFaces K, σ ⊆ τ → τ.card = σ.card + n →
      IsWeaklyRegular (MvPolynomial ι R ⧸ starIdeal R K τ) rs) :
    IsWeaklyRegular ((Finset ι → MvPolynomial ι R) ⧸ vanishing R K σ n) rs := by
  classical
  refine ((Submodule.quotientPi _).isWeaklyRegular_congr rs).mpr (isWeaklyRegular_pi rs fun ρ => ?_)
  by_cases hρ : (Disjoint ρ σ ∧ ρ.card = n) ∧ ρ ∪ σ ∈ augFaces K
  · rw [ite_eq_left hρ.1]
    exact h _ hρ.2 Finset.subset_union_right
      (by rw [Finset.card_union_of_disjoint hρ.1.1, hρ.1.2, add_comm])
  · have htop : (if Disjoint ρ σ ∧ ρ.card = n then starIdeal R K (ρ ∪ σ) else ⊤) = ⊤ := by
      split_ifs with hc
      · refine Ideal.eq_top_iff_one _ |>.mpr (mem_starIdeal_iff.mpr fun m hm => ?_)
        exact absurd ⟨hc, augFaces_down _ hm _ Finset.subset_union_right⟩ hρ
      · rfl
    rw [htop]
    have : Subsingleton (MvPolynomial ι R ⧸ (⊤ : Ideal (MvPolynomial ι R))) :=
      Ideal.Quotient.subsingleton_iff.mpr rfl
    exact IsWeaklyRegular.of_subsingleton rs

/-- One step of the complex: the exact sequence `0 → C/N_n → C/E_{n+1} → C/N_{n+1} → 0` of the
functions modulo the coboundaries and modulo the functions that vanish in the face rings. -/
theorem isWeaklyRegular_quotient_coboundaries_of_succ {σ : Finset ι} {n s : ℕ}
    (hac : ∀ j ≤ n, Acyc R (linkFaces K σ ∅) j) {rs : List (MvPolynomial ι R)}
    (h1 : IsWeaklyRegular ((Finset ι → MvPolynomial ι R) ⧸ vanishing R K σ (n + 1)) rs)
    (h2 : IsWeaklyRegular ((Finset ι → MvPolynomial ι R) ⧸ coboundaries R K σ (n + 1))
      (rs.take s)) :
    IsWeaklyRegular ((Finset ι → MvPolynomial ι R) ⧸ coboundaries R K σ n) (rs.take (s + 1)) := by
  have hle : coboundaries R K σ n ≤ (vanishing R K σ (n + 1)).comap
      (cobdry R (MvPolynomial ι R) (MvPolynomial ι R)) := by
    refine sup_le ?_ fun p hp => cobdry_mem_vanishing hp
    rintro _ ⟨q, rfl⟩
    rw [Submodule.mem_comap, cobdry_cobdry]
    exact zero_mem _
  refine isWeaklyRegular_of_exact s rs (Submodule.mapQ _ _ _ hle)
    (Submodule.factor (le_sup_right : _ ≤ coboundaries R K σ (n + 1))) ?_ ?_ ?_
    (isWeaklyRegular_take h1 _) h2
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr (mem_coboundaries_of_cobdry_mem hac hx)
  · intro x
    obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ x
    constructor
    · intro hx
      obtain ⟨_, ⟨q, rfl⟩, e, he, hp⟩ := Submodule.mem_sup.mp ((Submodule.Quotient.mk_eq_zero _).mp hx)
      refine ⟨Submodule.Quotient.mk q, ?_⟩
      have hp' : cobdry R _ _ q + e = p := hp
      rw [Submodule.mapQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← hp',
        sub_add_cancel_left]
      exact neg_mem he
    · rintro ⟨y, hy⟩
      obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective _ y
      rw [← hy]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_left ⟨q, rfl⟩)
  · exact Submodule.factor_surjective _

omit [Fintype ι] in
/-- At the start of the complex there is the face ring of the star of `σ`. -/
theorem isWeaklyRegular_quotient_coboundaries_zero_iff {σ : Finset ι}
    {rs : List (MvPolynomial ι R)} :
    IsWeaklyRegular ((Finset ι → MvPolynomial ι R) ⧸ coboundaries R K σ 0) rs ↔
      IsWeaklyRegular (MvPolynomial ι R ⧸ starIdeal R K σ) rs := by
  let φ : (Finset ι → MvPolynomial ι R) →ₗ[MvPolynomial ι R] MvPolynomial ι R ⧸ starIdeal R K σ :=
    (Submodule.mkQ (starIdeal R K σ)).comp (LinearMap.proj ∅)
  have hφ : Function.Surjective φ := fun x => by
    obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ x
    exact ⟨fun _ => p, rfl⟩
  have hker : coboundaries R K σ 0 = LinearMap.ker φ := by
    have h1 : ∀ p : Finset ι → MvPolynomial ι R, p ∈ LinearMap.ker φ ↔ p ∈ vanishing R K σ 0 := by
      intro p
      rw [LinearMap.mem_ker, mem_vanishing_iff]
      refine (Submodule.Quotient.mk_eq_zero _).trans (mem_starIdeal_iff.trans ⟨?_, ?_⟩)
      · rintro h ρ - hρ m hm
        obtain rfl := Finset.card_eq_zero.mp hρ
        exact h m (by rwa [Finset.empty_union] at hm)
      · intro h m hm
        exact h ∅ (Finset.disjoint_empty_left σ) Finset.card_empty m (by rwa [Finset.empty_union])
    refine le_antisymm (sup_le ?_ fun p hp => (h1 p).mpr hp)
      fun p hp => Submodule.mem_sup_right ((h1 p).mp hp)
    rintro _ ⟨q, rfl⟩
    rw [h1, mem_vanishing_iff]
    rintro ρ - hρ m -
    obtain rfl := Finset.card_eq_zero.mp hρ
    rw [cobdry_apply, Finset.sum_empty, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  exact ((Submodule.quotEquivOfEq _ _ hker).trans
    (φ.quotKerEquivOfSurjective hφ)).isWeaklyRegular_congr rs

/-! ### The last cohomology group -/

section Field

variable {k : Type*} [Field k]

/-- The constant cochains that are coboundaries on the faces with `n` vertices of the link of `σ`. -/
def constCoboundaries (k : Type*) [Field k] (K : PreAbstractSimplicialComplex ι) (σ : Finset ι)
    (n : ℕ) : Submodule k (Finset ι → k) :=
  LinearMap.range (cobdry k k k) ⊔
    { carrier := {a | ∀ ρ ∈ linkFaces K σ ∅, ρ.card = n → a ρ = 0}
      add_mem' := fun ha hb ρ h1 h2 => by rw [Pi.add_apply, ha ρ h1 h2, hb ρ h1 h2, add_zero]
      zero_mem' := fun _ _ _ => rfl
      smul_mem' := fun c _ ha ρ h1 h2 => by rw [Pi.smul_apply, ha ρ h1 h2, smul_zero] }

omit [Fintype ι] in
theorem mem_constCoboundaries_iff {σ : Finset ι} {n : ℕ} {a : Finset ι → k} :
    a ∈ constCoboundaries k K σ n ↔
      ∃ b, ∀ ρ ∈ linkFaces K σ ∅, ρ.card = n → a ρ = cobdry k k k b ρ := by
  constructor
  · intro ha
    obtain ⟨_, ⟨b, rfl⟩, e, he, rfl⟩ := Submodule.mem_sup.mp ha
    exact ⟨b, fun ρ h1 h2 => by rw [Pi.add_apply, he ρ h1 h2, add_zero]⟩
  · rintro ⟨b, hb⟩
    exact Submodule.mem_sup.mpr ⟨_, ⟨b, rfl⟩, a - cobdry k k k b,
      fun ρ h1 h2 => by rw [Pi.sub_apply, hb ρ h1 h2, sub_self], add_sub_cancel _ _⟩

omit [Fintype ι] in
theorem linkFaces_eq_of_subset {σ T : Finset ι} (hT : T ⊆ σ) :
    linkFaces K σ T = linkFaces K σ ∅ := by
  ext ρ
  change _ ∧ T ∪ (ρ ∪ σ) ∈ _ ↔ _ ∧ ∅ ∪ (ρ ∪ σ) ∈ _
  rw [Finset.empty_union, Finset.union_eq_right.mpr (hT.trans Finset.subset_union_right)]

/-- In the top degree, a function is a coboundary if and only if its coefficients at the monomials on
`σ` are coboundaries of the link of `σ`. -/
theorem mem_coboundaries_top_iff {σ : Finset ι} {n : ℕ}
    (hd : ∀ τ ∈ augFaces K, τ.card ≤ σ.card + n) {p : Finset ι → MvPolynomial ι k} :
    p ∈ coboundaries k K σ n ↔
      ∀ m : ι →₀ ℕ, m.support ⊆ σ → (fun ρ => (p ρ).coeff m) ∈ constCoboundaries k K σ n := by
  constructor
  · intro hp m hm
    obtain ⟨_, ⟨q, rfl⟩, e, he, rfl⟩ := Submodule.mem_sup.mp hp
    refine mem_constCoboundaries_iff.mpr ⟨fun ρ => (q ρ).coeff m, fun ρ hρ hn => ?_⟩
    rw [← linkFaces_eq_of_subset hm] at hρ
    rw [Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_cobdry,
      mem_vanishing_iff.mp he ρ hρ.1 hn m hρ.2, add_zero]
  · intro h
    refine mem_coboundaries_of_forall fun m => ?_
    by_cases hm : m.support ⊆ σ
    · by_cases h0 : (fun ρ => (p ρ).coeff m) = 0
      · refine ⟨0, fun ρ _ _ _ => ?_, fun _ => rfl⟩
        rw [map_zero]
        exact congrFun h0 ρ
      · obtain ⟨b, hb⟩ := mem_constCoboundaries_iff.mp (h m hm)
        refine ⟨b, fun ρ h1 h2 h3 => hb ρ ?_ h2, fun h => absurd h h0⟩
        rw [← linkFaces_eq_of_subset hm]
        exact ⟨h1, h3⟩
    · obtain ⟨b, hb, hb0⟩ := exists_primitive (R := k) (n := n) (linkFaces_down (K := K) σ m.support)
        (acyc_linkFaces m.support fun h => absurd h hm) (fun ρ => (p ρ).coeff m) (fun ρ hρ hn => by
          have h1 := hd _ (augFaces_down _ hρ.2 _ Finset.subset_union_right)
          rw [Finset.card_union_of_disjoint hρ.1] at h1
          omega)
      exact ⟨b, fun ρ h1 h2 h3 => hb ρ ⟨h1, h3⟩ h2, hb0⟩

/-- **The last cohomology group of the partition complex** is a finite sum of copies of the
polynomial ring of `σ`: it is the tensor product of this ring with the top cohomology group of the
link of `σ`. -/
theorem exists_linearEquiv_quotient_coboundaries_top {σ : Finset ι} {n : ℕ}
    (hd : ∀ τ ∈ augFaces K, τ.card ≤ σ.card + n) :
    ∃ r : ℕ, Nonempty (((Finset ι → MvPolynomial ι k) ⧸ coboundaries k K σ n) ≃ₗ[MvPolynomial ι k]
      (Fin r → MvPolynomial ι k ⧸ RingHom.ker (toFace k σ))) := by
  classical
  let B := constCoboundaries k K σ n
  let φ : (Finset ι → k) →ₗ[k] (Fin (Module.finrank k ((Finset ι → k) ⧸ B)) → k) :=
    (Module.finBasis k ((Finset ι → k) ⧸ B)).equivFun.toLinearMap.comp B.mkQ
  have hφs : Function.Surjective φ :=
    (Module.finBasis k ((Finset ι → k) ⧸ B)).equivFun.surjective.comp B.mkQ_surjective
  have hφ0 : ∀ a, φ a = 0 ↔ a ∈ B := fun a =>
    ((Module.finBasis k ((Finset ι → k) ⧸ B)).equivFun.map_eq_zero_iff (x := B.mkQ a)).trans
      (Submodule.Quotient.mk_eq_zero B)
  -- The same map with polynomials as coefficients.
  let g : (Finset ι → MvPolynomial ι k) →ₗ[MvPolynomial ι k]
      (Fin (Module.finrank k ((Finset ι → k) ⧸ B)) → MvPolynomial ι k) :=
    LinearMap.pi fun c => ∑ ρ, (C (φ (Pi.single ρ 1) c) : MvPolynomial ι k) •
      (LinearMap.proj ρ : (Finset ι → MvPolynomial ι k) →ₗ[MvPolynomial ι k] MvPolynomial ι k)
  have hg : ∀ p c m, (g p c).coeff m = φ (fun ρ => (p ρ).coeff m) c := by
    intro p c m
    have h1 : g p c = ∑ ρ, C (φ (Pi.single ρ 1) c) * p ρ := by simp [g]
    rw [h1, coeff_sum, LinearMap.pi_apply_eq_sum_univ φ, Finset.sum_apply]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have h2 : (Pi.single ρ 1 : Finset ι → k) = fun η => if ρ = η then 1 else 0 := by
      funext η
      simp [Pi.single_apply, eq_comm]
    rw [coeff_C_mul, Pi.smul_apply, smul_eq_mul, mul_comm, h2]
  let G := (LinearMap.pi fun c => (Submodule.mkQ (RingHom.ker (toFace k σ))).comp
    (LinearMap.proj c)).comp g
  have hG0 : ∀ p, G p = 0 ↔ p ∈ coboundaries k K σ n := by
    intro p
    rw [mem_coboundaries_top_iff hd, funext_iff]
    have h1 : ∀ c, G p c = 0 ↔ ∀ m : ι →₀ ℕ, m.support ⊆ σ → (g p c).coeff m = 0 := by
      intro c
      refine (Submodule.Quotient.mk_eq_zero _).trans (RingHom.mem_ker.trans
        (toFace_eq_zero_iff.trans ⟨fun h m hm => ?_, fun h m hm hs => ?_⟩))
      · by_contra h0
        exact h m (mem_support_iff.mpr h0) hm
      · exact mem_support_iff.mp hm (h m hs)
    constructor
    · intro h m hm
      refine (hφ0 _).mp (funext fun c => ?_)
      rw [← hg]
      exact (h1 c).mp (h c) m hm
    · intro h c
      refine (h1 c).mpr fun m hm => ?_
      rw [hg, (hφ0 _).mpr (h m hm)]
      rfl
  have hGs : Function.Surjective G := by
    intro y
    choose x hx using fun c => Submodule.mkQ_surjective _ (y c)
    choose s hs using fun c => hφs (Pi.single c 1)
    refine ⟨fun ρ => ∑ c, C (s c ρ) * x c, funext fun c => ?_⟩
    rw [← hx c]
    change Submodule.mkQ _ (g _ c) = _
    congr 1
    ext m
    rw [hg]
    have h2 : (fun ρ => (∑ c, C (s c ρ) * x c).coeff m) = ∑ c, (x c).coeff m • s c := by
      funext ρ
      rw [coeff_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun c _ => by
        rw [coeff_C_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [h2, map_sum, Finset.sum_apply, Finset.sum_eq_single c]
    · rw [map_smul, hs, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro c' _ hc
      rw [map_smul, hs, Pi.smul_apply, Pi.single_eq_of_ne hc.symm, smul_zero]
    · exact fun h => absurd (Finset.mem_univ c) h
  have hker : coboundaries k K σ n = LinearMap.ker G :=
    Submodule.ext fun p => ((hG0 p).symm.trans LinearMap.mem_ker.symm)
  exact ⟨_, ⟨(Submodule.quotEquivOfEq _ _ hker).trans (G.quotKerEquivOfSurjective hGs)⟩⟩

/-! ### The main induction -/

/-- **The face rings of the stars of faces have regular sequences of linear forms.** Let the faces of
`K` have at most `d` vertices, and let the reduced homology of the link of every face `σ`, with
coefficients in the field `k`, vanish for the chains on fewer than `d - |σ|` vertices. If for every
face `σ` the restrictions of the first `|σ|` of the `d` linear forms to `σ` are a basis of the linear
forms on `σ`, the linear forms are a weakly regular sequence on the face ring of the star of `σ`. -/
theorem isWeaklyRegular_starIdeal {d : ℕ} (hd : ∀ σ ∈ augFaces K, σ.card ≤ d)
    (hac : ∀ σ ∈ augFaces K, ∀ j < d - σ.card, Acyc k (linkFaces K σ ∅) j)
    {Θ : Matrix (Fin d) ι k}
    (hΘ : ∀ σ ∈ augFaces K, ∀ h : σ.card ≤ d, SpansFace (Θ.submatrix (Fin.castLE h) id) σ)
    {σ : Finset ι} (hσ : σ ∈ augFaces K) :
    IsWeaklyRegular (MvPolynomial ι k ⧸ starIdeal k K σ) (formList Θ) := by
  induction hn : d - σ.card using Nat.strong_induction_on generalizing σ with
  | _ e ih =>
    have hσd := hd σ hσ
    have key : ∀ i ≤ e, IsWeaklyRegular ((Finset ι → MvPolynomial ι k) ⧸ coboundaries k K σ (e - i))
        ((formList Θ).take (σ.card + i)) := by
      intro i
      induction i with
      | zero =>
        intro _
        obtain ⟨r, ⟨E⟩⟩ := exists_linearEquiv_quotient_coboundaries_top (k := k) (K := K) (σ := σ)
          (n := e) fun τ hτ => (hd τ hτ).trans (by omega)
        rw [Nat.sub_zero, Nat.add_zero, E.isWeaklyRegular_congr, take_formList Θ hσd]
        exact isWeaklyRegular_pi _ fun _ =>
          isWeaklyRegular_quotient_ker_toFace (hΘ σ hσ hσd) rfl
      | succ i hi =>
        intro hie
        have h1 : e - (i + 1) + 1 = e - i := by omega
        refine isWeaklyRegular_quotient_coboundaries_of_succ (n := e - (i + 1)) (s := σ.card + i)
          (fun j hj => hac σ hσ j (by omega)) ?_ (by rw [h1]; exact hi (by omega))
        exact isWeaklyRegular_quotient_vanishing fun τ hτ _ hc => ih (d - τ.card) (by omega) hτ rfl
    have h := key e le_rfl
    rw [Nat.sub_self, isWeaklyRegular_quotient_coboundaries_zero_iff,
      List.take_of_length_le (by rw [length_formList]; omega)] at h
    exact h

end Field

end TopComb.FaceRing
