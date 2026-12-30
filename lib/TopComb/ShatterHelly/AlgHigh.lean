module

public import TopComb.ShatterHelly.AlgStrand
public import Mathlib.LinearAlgebra.Lagrange

/-!
# General linear forms and high internal degrees

Let the forms `ℓ 0, …, ℓ (t - 1)` span the linear forms in the variables of every set with at most
`t` elements. The Vandermonde forms `ℓ s = ∑ k, (a k) ^ s x_k` with distinct coefficients `a k`
have this property (`spansForms_vandermonde`). If a diagram is zero at all sets with more than `t`
elements, then the homology of its Koszul complex for these forms vanishes in all internal degrees
greater than `t` (`acyclic_kos_of_spansForms`).
-/

@[expose] public section

open Finset

namespace TopComb.ShatterHelly

open TopComb.AlgebraicHelly TopComb.AlgebraicHelly.SubchainDiagram

universe u v

variable {K : Type u} [Field K] {n : ℕ}
variable {E : ℕ → Type v} [∀ q, AddCommGroup (E q)] [∀ q, Module K (E q)]
variable {bd : ∀ q, E (q + 1) →ₗ[K] E q}

/-- The restrictions of the forms `l 0, …, l (t - 1)` to the variables of every set with at most
`t` elements span all linear forms in these variables. -/
def SpansForms (l : ℕ → Fin n → K) (t : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ t → ∀ c : Fin n → K,
    ∃ e : ℕ → K, ∀ k ∈ S, c k = ∑ s ∈ range t, e s * l s k

/-- The Vandermonde forms with distinct coefficients. -/
theorem spansForms_vandermonde {a : Fin n → K} (ha : Function.Injective a) (t : ℕ) :
    SpansForms (fun s k => a k ^ s) t := by
  intro S hS c
  let p := Lagrange.interpolate S a c
  refine ⟨p.coeff, fun k hk => ?_⟩
  have h1 : p.degree < S.card := Lagrange.degree_interpolate_lt c ha.injOn
  have h2 : p.natDegree < t := by
    rcases eq_or_ne p 0 with h | h
    · rw [h, Polynomial.natDegree_zero]
      have := card_pos.mpr ⟨k, hk⟩
      omega
    · exact ((Polynomial.natDegree_lt_iff_degree_lt h).mpr h1).trans_le hS
  rw [← Polynomial.eval_eq_sum_range' h2]
  exact (Lagrange.eval_interpolate_at_node c ha.injOn hk).symm

variable (hbd : ∀ q x, bd q (bd (q + 1) x) = 0) (V : Diagram n bd)

/-- A linear form without the variables in `S` acts as zero on the part with the support `S`. -/
theorem baseAct_singleton_eq_zero {S : Finset (Fin n)} {c : Fin n → K} (hc : ∀ k ∈ S, c k = 0)
    {h j : ℤ} {f : (Fin n → ℕ) → ∀ q, E q} (hf : f ∈ baseG V {S} h j) :
    baseAct E {S} c f = 0 := by
  funext a q
  by_cases ha : msupp a = S
  · rw [baseAct_of_mem (𝒮 := {S}) _ _ _ ha]
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ S
    · rw [hc i hi, zero_smul]
    · have h1 : f (a + Pi.single i 1) q = 0 := eq_zero_of_mem_baseG hf q fun h2 => hi (by
        have h3 : msupp (a + Pi.single i 1) = S := h2
        rw [← h3, msupp_add_single]
        exact mem_insert_self _ _)
      rw [h1, smul_zero]
  · exact baseAct_of_notMem (𝒮 := {S}) _ _ _ ha

/-- In the Koszul complex of the part with a support of at most `t` elements all linear forms are
homotopic to zero. -/
theorem nullHomotopic_kos_singleton {l : ℕ → Fin n → K} {t : ℕ} (hl : SpansForms l t)
    {S : Finset (Fin n)} (hS : S.card ≤ t) (c : Fin n → K) :
    (kos l t (base hbd V {S} Set.ordConnected_singleton)).NullHomotopic c := by
  obtain ⟨e, he⟩ := hl S hS c
  have h1 : c = ∑ s ∈ range t, e s • l s + (c - ∑ s ∈ range t, e s • l s) := by abel
  rw [h1]
  refine GradedComplex.NullHomotopic.add (GradedComplex.NullHomotopic.sum fun s hs =>
    (GradedComplex.nullHomotopic_kos l _ (Finset.mem_range.mp hs)).smul (e s)) ?_
  refine GradedComplex.NullHomotopic.kos ?_ l t
  refine GradedComplex.nullHomotopic_of_act_eq_zero fun {h j f} hf => ?_
  refine baseAct_singleton_eq_zero V (fun k hk => ?_) hf
  rw [Pi.sub_apply, he k hk, Finset.sum_apply]
  simp

theorem acyclic_kos_of_G_eq_zero {L : Type u} [AddCommGroup L] [Module K L]
    {P : GradedComplex.{u, v, u} K L} (H : ∀ h j, ∀ x ∈ P.G h j, x = 0) (l : ℕ → L) (t : ℕ)
    (h j : ℤ) : (kos l t P).Acyclic h j :=
  GradedComplex.acyclic_kos_weight l (d := h + j - 1)
    (fun h' j' _ x hx _ => ⟨0, zero_mem _, by rw [map_zero, H h' j' x hx]⟩) t h j (by omega)

theorem acyclic_kos_singleton {l : ℕ → Fin n → K} {t : ℕ} (hl : SpansForms l t)
    (hV : ∀ S : Finset (Fin n), t < S.card → ∀ q, V.V S q = ⊥) (S : Finset (Fin n))
    {h j : ℤ} (hj : (t : ℤ) < j) :
    (kos l t (base hbd V {S} Set.ordConnected_singleton)).Acyclic h j := by
  rcases lt_or_ge t S.card with hS | hS
  · refine acyclic_kos_of_G_eq_zero (fun h j f hf => ?_) l t h j
    funext a q
    by_contra h1
    obtain ⟨-, -, h2⟩ := (hf a q).2 h1
    have h3 := (hf a q).1
    rw [show msupp a = S from h2, hV S hS q] at h3
    exact h1 h3
  · refine GradedComplex.acyclic_of_kos_homotopy (varForm K n) n
      (fun k _ => nullHomotopic_kos_singleton hbd V hl hS _) (fun h j hj => ?_) h j hj
    refine (KosIso.kosKos l (varForm K n) (base hbd V {S} Set.ordConnected_singleton) n t).acyclic
      (GradedComplex.acyclic_kos_internal l (s := n) (fun h j hj => ?_) t h j (by omega))
    exact acyclic_kos_var_of_lt hbd V Set.ordConnected_singleton hj

/-- **High internal degrees.** If the forms span the linear forms in the variables of each set with
at most `t` elements and the diagram is zero at the larger sets, then the homology of the Koszul
complex vanishes in the internal degrees greater than `t`. -/
theorem acyclic_kos_of_spansForms {l : ℕ → Fin n → K} {t : ℕ} (hl : SpansForms l t)
    (hV : ∀ S : Finset (Fin n), t < S.card → ∀ q, V.V S q = ⊥) :
    ∀ (𝒮 : Set (Finset (Fin n))) (h𝒮 : 𝒮.OrdConnected) {h j : ℤ}, (t : ℤ) < j →
      (kos l t (base hbd V 𝒮 h𝒮)).Acyclic h j := by
  intro 𝒮
  induction hN : 𝒮.ncard generalizing 𝒮 with
  | zero =>
    intro h𝒮 h j _
    have h0 : 𝒮 = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hN
    refine acyclic_kos_of_G_eq_zero (fun h j f hf => ?_) l t h j
    funext a q
    exact eq_zero_of_mem_baseG hf q (by simp [h0])
  | succ N ih =>
    intro h𝒮 h j hj
    have hne : 𝒮.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
    obtain ⟨S, hS⟩ := (Set.toFinite 𝒮).exists_maximal hne
    refine ((splitSeq hbd V h𝒮 hS).kos l t).acyclic (ih _ ?_ _ hj)
      (acyclic_kos_singleton hbd V hl hV S hj)
    rw [Set.ncard_sdiff_singleton_of_mem hS.prop, hN]
    rfl

end TopComb.ShatterHelly
