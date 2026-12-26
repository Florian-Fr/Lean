module

public import TopComb.Leray.VertexSequence
public import Mathlib.LinearAlgebra.Trace

/-!
# Acyclic carriers and fixed faces

Two tools for simplicial complexes given as families of finite sets closed under subsets, with the
set-indexed chains of `TopComb.SetChain` and coefficients in a commutative ring.

* `TopComb.Leray.exists_chainMap_of_carrier`: **the theorem of acyclic carriers**, in the form in
  which every carrier is acyclic only in the one degree that is needed: if `T s` is a complex for
  every face `s` of `S`, monotone in `s`, and the cycles of `T s` with `|s| - 1` vertices bound,
  then there is an augmented chain map `φ` such that `φ s` is a chain of `T s`;
* `TopComb.Leray.exists_apply_ne_zero_of_cone`: **a fixed face**: if an augmented chain map of a
  finite complex into itself factors through a cone, then some nonempty face `s` has a nonzero
  coefficient in the image of `s`. This is the Lefschetz fixed point formula for a map that is
  homotopic to a constant map.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain

namespace TopComb.Leray

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {R : Type*} [CommRing R]

/-- **Acyclic carriers.** Let `S` be a complex on a finite set of vertices, and let `T s` be a
family of faces for every `s`, with `T t ⊆ T s` for `t ⊆ s` and `∅ ∈ T ∅`. If for every nonempty
face `s` of `S` the cycles of `T s` with `|s| - 1` vertices bound in `T s`, then there is a linear
map `φ` of chains with `φ ∅ = ∅` and `∂ φ = φ ∂` on `S` that sends every face `s` of `S` to a chain
of `T s` with `|s|` vertices. -/
theorem exists_chainMap_of_carrier [Fintype α] {S : Set (Finset α)} (hS : IsLowerSet S)
    {T : Finset α → Set (Finset β)} (hT : ∀ s t, t ⊆ s → T t ⊆ T s) (h0 : ∅ ∈ T ∅)
    (hA : ∀ s ∈ S, s.Nonempty → Acyc R (T s) (#s - 1)) :
    ∃ φ : (Finset α →₀ R) →ₗ[R] (Finset β →₀ R), φ (single ∅ 1) = single ∅ 1 ∧
      (∀ s ∈ S, supp R (T s) #s (φ (single s 1))) ∧
      ∀ s ∈ S, bd R (φ (single s 1)) = φ (bdFace R s) := by
  classical
  have key : ∀ n, ∃ φ : (Finset α →₀ R) →ₗ[R] (Finset β →₀ R), φ (single ∅ 1) = single ∅ 1 ∧
      (∀ s ∈ S, #s ≤ n → supp R (T s) #s (φ (single s 1))) ∧
      ∀ s ∈ S, #s ≤ n → bd R (φ (single s 1)) = φ (bdFace R s) := by
    intro n
    induction n with
    | zero =>
      have h1 : ∀ s : Finset α, #s ≤ 0 → s = ∅ := fun s hs => card_eq_zero.1 (Nat.le_zero.1 hs)
      refine ⟨linearCombination R fun _ => single ∅ 1, by simp, fun s _ hs => ?_, fun s _ hs => ?_⟩
      · obtain rfl := h1 s hs
        rw [linearCombination_single, one_smul]
        exact Finsupp.single_mem_supported R _ ⟨h0, rfl⟩
      · obtain rfl := h1 s hs
        simp [bd_single_one, bdFace]
    | succ n ih =>
      obtain ⟨φ, hφ0, hφs, hφb⟩ := ih
      -- the chains needed on the faces with `n + 1` vertices
      have hex : ∀ s, ∃ y : Finset β →₀ R, s ∈ S → #s = n + 1 →
          supp R (T s) (n + 1) y ∧ bd R y = φ (bdFace R s) := by
        intro s
        by_cases hs : s ∈ S ∧ #s = n + 1
        · obtain ⟨hs, hn⟩ := hs
          have he : ∀ v ∈ s, s.erase v ∈ S ∧ #(s.erase v) = n := fun v hv =>
            ⟨hS (erase_subset v s) hs, by rw [card_erase_of_mem hv, hn]; rfl⟩
          have h1 : supp R (T s) n (φ (bdFace R s)) := by
            unfold supp
            rw [bdFace, map_sum]
            refine Submodule.sum_mem _ fun v hv => ?_
            rw [map_smul]
            refine Submodule.smul_mem _ _ (supp_mono R (hT _ _ (erase_subset v s)) ?_)
            have := hφs _ (he v hv).1 (he v hv).2.le
            rwa [(he v hv).2] at this
          have h2 : bd R (φ (bdFace R s)) = 0 := by
            have : bd R (φ (bdFace R s)) = φ (bd R (bdFace R s)) := by
              rw [bdFace]
              simp only [map_sum, map_smul]
              refine Finset.sum_congr rfl fun v hv => ?_
              rw [hφb _ (he v hv).1 (he v hv).2.le, bd_single_one]
            rw [this, bd_bdFace, map_zero]
          have h3 := hA s hs (card_pos.1 (by omega))
          rw [hn, Nat.add_sub_cancel] at h3
          obtain ⟨y, hy, hyb⟩ := h3 _ h1 h2
          exact ⟨y, fun _ _ => ⟨hy, hyb⟩⟩
        · exact ⟨0, fun h h' => absurd ⟨h, h'⟩ hs⟩
      choose y hy using hex
      let φ' : (Finset α →₀ R) →ₗ[R] (Finset β →₀ R) :=
        linearCombination R fun s => if #s = n + 1 then y s else φ (single s 1)
      have h1 : ∀ s, #s = n + 1 → φ' (single s 1) = y s := fun s hs => by
        simp [φ', hs]
      have h2 : ∀ s, #s ≠ n + 1 → φ' (single s 1) = φ (single s 1) := fun s hs => by
        simp [φ', hs]
      have h3 : ∀ s, #s ≤ n + 1 → φ' (bdFace R s) = φ (bdFace R s) := fun s hs => by
        rw [bdFace]
        simp only [map_sum, map_smul]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [h2 _ (by rw [card_erase_of_mem hv]; have := card_pos.2 ⟨v, hv⟩; omega)]
      refine ⟨φ', ?_, fun s hs hn => ?_, fun s hs hn => ?_⟩
      · rw [h2 _ (by simp), hφ0]
      · by_cases hc : #s = n + 1
        · rw [h1 s hc, hc]
          exact (hy s hs hc).1
        · rw [h2 s hc]
          exact hφs s hs (by omega)
      · rw [h3 s hn]
        by_cases hc : #s = n + 1
        · rw [h1 s hc]
          exact (hy s hs hc).2
        · rw [h2 s hc]
          exact hφb s hs (by omega)
  obtain ⟨φ, h1, h2, h3⟩ := key (Fintype.card α)
  exact ⟨φ, h1, fun s hs => h2 s hs (card_le_univ s), fun s hs => h3 s hs (card_le_univ s)⟩

/-- **A fixed face.** Let `S` be a nonempty complex on a finite set of vertices, and let `Q` be a
cone with apex `v`. Let `ψ` and `φ` be augmented chain maps from the chains of `S` to those of `Q`
and back. Over a nonzero ring there is a nonempty face `s` of `S` that has a nonzero coefficient in
`φ (ψ s)`. -/
theorem exists_apply_ne_zero_of_cone [Fintype α] [Nontrivial R] {S : Set (Finset α)}
    (hS : IsLowerSet S) (hne : S.Nonempty) {Q : Set (Finset β)} {v : β}
    (hv : ∀ c ∈ Q, insert v c ∈ Q) {ψ : (Finset α →₀ R) →ₗ[R] (Finset β →₀ R)}
    {φ : (Finset β →₀ R) →ₗ[R] (Finset α →₀ R)} (hψ0 : ψ (single ∅ 1) = single ∅ 1)
    (hφ0 : φ (single ∅ 1) = single ∅ 1) (hψs : ∀ s ∈ S, supp R Q #s (ψ (single s 1)))
    (hφs : ∀ c ∈ Q, supp R S #c (φ (single c 1)))
    (hψb : ∀ s ∈ S, bd R (ψ (single s 1)) = ψ (bdFace R s))
    (hφb : ∀ c ∈ Q, bd R (φ (single c 1)) = φ (bdFace R c)) :
    ∃ s ∈ S, s.Nonempty ∧ φ (ψ (single s 1)) s ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have h0S : ∅ ∈ S := let ⟨s, hs⟩ := hne; hS (empty_subset s) hs
  -- the projection to the chains of `S`, and the sign operator
  let p : (Finset α →₀ R) →ₗ[R] (Finset α →₀ R) :=
    linearCombination R fun s => if s ∈ S then single s 1 else 0
  let ε : (Finset α →₀ R) →ₗ[R] (Finset α →₀ R) :=
    linearCombination R fun s => (-1 : R) ^ #s • single s 1
  have hp : ∀ s ∈ S, p (single s 1) = single s 1 := fun s hs => by simp [p, hs]
  have hp' : ∀ s ∉ S, p (single s 1) = 0 := fun s hs => by simp [p, hs]
  have hpS : ∀ {n c}, supp R S n c → p c = c := fun {n c} hc =>
    eq_of_supp R hc p LinearMap.id fun s hs _ => hp s hs
  have hε : ∀ {n c}, supp R S n c → ε c = (-1 : R) ^ n • c := fun {n c} hc =>
    eq_of_supp R hc ε ((-1 : R) ^ n • LinearMap.id) fun s _ hs => by simp [ε, hs]
  let D := bd R ∘ₗ p
  let G := φ ∘ₗ cone R v ∘ₗ ψ ∘ₗ p
  have hsG : ∀ s ∈ S, supp R S (#s + 1) (G (single s 1)) := by
    intro s hs
    simp only [G, LinearMap.comp_apply, hp s hs]
    refine supp_map R (S := Q) (n := #s + 1) (fun c hc hcs => hcs ▸ hφs c hc) ?_
    rw [supp_iff]
    intro c hc
    obtain ⟨t, ht, hvt, rfl⟩ := exists_of_cone_apply_ne_zero R hc
    obtain ⟨h1, h2⟩ := (supp_iff R).1 (hψs s hs) t ht
    exact ⟨hv t h1, by rw [card_insert_of_notMem hvt, h2]⟩
  have hbS : ∀ s ∈ S, s.Nonempty → supp R S (#s - 1) (bdFace R s) := by
    intro s hs hsne
    rw [← bd_single_one]
    refine supp_bd R (fun s hs t ht => hS ht hs) ?_
    rw [Nat.sub_add_cancel hsne.card_pos]
    exact Finsupp.single_mem_supported R _ ⟨hs, rfl⟩
  have hb0 : bdFace R (∅ : Finset α) = 0 := by simp [bdFace]
  have hcomm : ∀ {n c}, supp R Q n c → bd R (φ c) = φ (bd R c) := fun {n c} hc =>
    eq_of_supp R hc (bd R ∘ₗ φ) (φ ∘ₗ bd R) fun c hc _ => by
      simp only [LinearMap.comp_apply, hφb c hc, bd_single_one]
  -- the homotopy `D G + G D = φ ψ` on the chains of `S`
  have hhom : ∀ s ∈ S, D (G (single s 1)) + G (D (single s 1)) = φ (ψ (single s 1)) := by
    intro s hs
    have h1 : D (G (single s 1)) = bd R (G (single s 1)) := by
      simp only [D, LinearMap.comp_apply, hpS (hsG s hs)]
    have h2 : p (bdFace R s) = bdFace R s := by
      rcases s.eq_empty_or_nonempty with rfl | hsne
      · rw [hb0, map_zero]
      · exact hpS (hbS s hs hsne)
    have h3 : supp R Q (#s + 1) (cone R v (ψ (single s 1))) := by
      rw [supp_iff]
      intro c hc
      obtain ⟨t, ht, hvt, rfl⟩ := exists_of_cone_apply_ne_zero R hc
      obtain ⟨h1, h2⟩ := (supp_iff R).1 (hψs s hs) t ht
      exact ⟨hv t h1, by rw [card_insert_of_notMem hvt, h2]⟩
    rw [h1]
    simp only [D, G, LinearMap.comp_apply, hp s hs, bd_single_one, h2]
    rw [hcomm h3, bd_cone_eq, map_sub, hψb s hs, sub_add_cancel]
  -- the alternating trace of `φ ψ` is zero
  have hanti : ε ∘ₗ D = -(D ∘ₗ ε) := by
    refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.neg_apply]
    have h1 : ε (single s 1) = (-1 : R) ^ #s • single s 1 := by simp [ε]
    rw [h1, map_smul]
    by_cases hs : s ∈ S
    · simp only [D, LinearMap.comp_apply, hp s hs, bd_single_one]
      rcases s.eq_empty_or_nonempty with rfl | hsne
      · rw [hb0, map_zero, smul_zero, neg_zero]
      · rw [hε (hbS s hs hsne)]
        conv_rhs => rw [← Nat.sub_add_cancel hsne.card_pos, pow_succ, mul_neg, mul_one, neg_smul,
          neg_neg]
    · simp only [D, LinearMap.comp_apply, hp' s hs, map_zero, smul_zero, neg_zero]
  have htr : LinearMap.trace R (Finset α →₀ R) (ε ∘ₗ (D ∘ₗ G + G ∘ₗ D)) = 0 := by
    have h1 : LinearMap.trace R (Finset α →₀ R) ((ε ∘ₗ G) ∘ₗ D) =
        LinearMap.trace R (Finset α →₀ R) (D ∘ₗ (ε ∘ₗ G)) := LinearMap.trace_mul_comm R _ _
    have h2 : ε ∘ₗ (D ∘ₗ G + G ∘ₗ D) = (ε ∘ₗ D) ∘ₗ G + (ε ∘ₗ G) ∘ₗ D := by
      rw [LinearMap.comp_add]; rfl
    have h3 : (ε ∘ₗ D) ∘ₗ G + D ∘ₗ (ε ∘ₗ G) = 0 := by
      refine LinearMap.ext fun x => ?_
      have h4 : ε (D (G x)) = -D (ε (G x)) := LinearMap.congr_fun hanti (G x)
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h4 ⊢
      rw [h4, neg_add_cancel]
    rw [h2, map_add, h1, ← map_add, h3, map_zero]
  -- it is also equal to the coefficient at the empty face
  rw [LinearMap.trace_eq_matrix_trace R (Finsupp.basisSingleOne (R := R)), Matrix.trace] at htr
  have hdiag : ∀ s : Finset α, Matrix.diag (LinearMap.toMatrix Finsupp.basisSingleOne
      Finsupp.basisSingleOne (ε ∘ₗ (D ∘ₗ G + G ∘ₗ D))) s = if s = ∅ then (1 : R) else 0 := by
    intro s
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    simp only [Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply, Finsupp.coe_basisSingleOne,
      LinearMap.comp_apply, LinearMap.add_apply]
    by_cases hs : s ∈ S
    · have h1 : supp R S #s (φ (ψ (single s 1))) :=
        supp_map R (fun c hc hcs => hcs ▸ hφs c hc) (hψs s hs)
      rw [hhom s hs, hε h1, Finsupp.smul_apply]
      split_ifs with h
      · subst h
        rw [hψ0, hφ0]
        simp
      · rw [hcon s hs (nonempty_iff_ne_empty.2 h), smul_zero]
    · have h1 : D (single s 1) = 0 := by simp only [D, LinearMap.comp_apply, hp' s hs, map_zero]
      have h2 : G (single s 1) = 0 := by simp only [G, LinearMap.comp_apply, hp' s hs, map_zero]
      rw [h1, h2, map_zero, map_zero, add_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply,
        ite_eq_right]
      rintro rfl
      exact hs h0S
  simp only [hdiag, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at htr
  exact one_ne_zero htr

end TopComb.Leray
