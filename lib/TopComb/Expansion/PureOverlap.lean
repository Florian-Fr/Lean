module

public import TopComb.Expansion.Building
public import TopComb.Expansion.Overlap

/-!
# Topological overlap for pure complexes and for buildings

Let `A` be a finite simplicial complex that is pure of dimension `d`, with the norm that weights a
face by the number of the `d`-faces containing it, divided so that the faces of each dimension have
total weight `1`. If `A` is a coboundary expander in the degrees below `d`, then for every
continuous map `f : |A| → ℝ^d` a positive fraction of the `d`-faces have images with a common point.
The fraction depends only on `d` and on the expansion constant. This is Theorem 4.1 of A. Lubotzky,
R. Meshulam, S. Mozes, *Expansion of building-like complexes* (arXiv:1407.6303), for the target
`ℝ^d`; the theorem is due to M. Gromov (2010).

Local sparsity, a hypothesis of `topological_overlap`, is not needed here: if a vertex `v` lies in a
large fraction of the `d`-faces, then the point `f(v)` lies in the images of all these faces.

* `overlap_of_isExpanding_cx`, `overlap_of_isExpanding`: the theorem for complexes in the standard
  simplex and for polyhedra of abstract complexes;
* `overlap_of_acyclicCarriers`: building-like complexes (Corollary 4.2 of arXiv:1407.6303);
* `overlap_building`: the overlap theorem for finite buildings with a group of isometries that is
  transitive on the chambers;
* `overlap_flags`: **a continuous map from the flag complex of the subspaces of a vector space of
  dimension `d + 2` over a finite field to `ℝ^d`** maps a fraction of the complete flags that does
  not depend on the field to sets with a common point.
-/

@[expose] public section

noncomputable section

universe u v w

open Finset TauCeti TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex

namespace TopComb.Expansion

/-! ### The norm of a pure complex -/

section Norm

variable {α : Type*} [Fintype α] {S : Set (Finset α)} {r : ℕ}

/-- In a pure complex every face has a positive weight. -/
theorem topNorm_faithful (hpure : ∀ s ∈ S, ∃ σ ∈ S, #σ = r ∧ s ⊆ σ) :
    (topNorm S r).Faithful S := by
  classical
  intro s hs
  obtain ⟨σ, hσ, hσr, hsσ⟩ := hpure s hs
  rw [topNorm, FaceNorm.ofWeight_apply, Finset.sum_singleton]
  have h1 : σ ∈ SetChain.facesFin S r := SetChain.mem_facesFin.2 ⟨hσ, hσr⟩
  refine div_pos ?_ (mul_pos ?_ ?_)
  · exact_mod_cast Finset.card_pos.2 ⟨σ, Finset.mem_filter.2 ⟨h1, hsσ⟩⟩
  · exact_mod_cast Nat.choose_pos (hσr ▸ Finset.card_le_card hsσ)
  · exact_mod_cast Finset.card_pos.2 ⟨σ, h1⟩

/-- The weight of a set of faces with `r` vertices is their fraction. -/
theorem topNorm_apply_top {A : Finset (Finset α)} (hA : A ⊆ SetChain.facesFin S r) :
    topNorm S r A = #A / #(SetChain.facesFin S r) := by
  classical
  rw [topNorm, FaceNorm.ofWeight_apply, div_eq_mul_inv, ← nsmul_eq_mul]
  refine Finset.sum_eq_card_nsmul fun s hs => ?_
  have h1 := (SetChain.mem_facesFin.1 (hA hs)).2
  have h2 : (SetChain.facesFin S r).filter (s ⊆ ·) = {s} := by
    ext t
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨h3, h4⟩
      exact (Finset.eq_of_subset_of_card_le h4 (by rw [(SetChain.mem_facesFin.1 h3).2, h1])).symm
    · rintro rfl
      exact ⟨hA hs, subset_rfl⟩
  have h3 : #((SetChain.facesFin S r).filter (s ⊆ ·)) = 1 := by rw [h2, Finset.card_singleton]
  rw [h1, Nat.choose_self, Nat.cast_one, one_mul, ← one_div]
  congr 1
  rw [← Nat.cast_one, Nat.cast_inj]
  convert h3

/-- If every vertex lies in at most `β` of the `F` faces with `r` vertices, the faces with `n`
vertices that meet a given set `τ` have norm at most `|τ| β / F`. -/
theorem topNorm_filter_not_disjoint_le [DecidableEq α] {n : ℕ} (hn : n ≤ r) {β : ℝ}
    (hβ : ∀ v, (#((SetChain.facesFin S r).filter (v ∈ ·)) : ℝ) ≤ β) (τ : Finset α)
    (hF : (SetChain.facesFin S r).Nonempty) :
    topNorm S r ((SetChain.facesFin S n).filter fun σ => ¬ Disjoint σ τ) ≤
      #τ * β / #(SetChain.facesFin S r) := by
  classical
  set F := SetChain.facesFin S r with hFdef
  set A := (SetChain.facesFin S n).filter fun σ => ¬ Disjoint σ τ with hA
  have hF0 : (0 : ℝ) < #F := by exact_mod_cast hF.card_pos
  have hc : (0 : ℝ) < r.choose n := by exact_mod_cast Nat.choose_pos hn
  have h1 : topNorm S r A = (∑ s ∈ A, #(F.filter (s ⊆ ·)) : ℕ) / (r.choose n * #F) := by
    rw [topNorm, FaceNorm.ofWeight_apply]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [(SetChain.mem_facesFin.1 (Finset.mem_filter.1 hs).1).2]
    congr!
  have h2 : ∑ s ∈ A, #(F.filter (s ⊆ ·)) ≤ (∑ v ∈ τ, #(F.filter (v ∈ ·))) * r.choose n := by
    calc _ = ∑ σ ∈ F, #(A.filter (· ⊆ σ)) := by
          simp_rw [Finset.card_filter]
          exact Finset.sum_comm
      _ ≤ ∑ σ ∈ F, ∑ v ∈ τ, if v ∈ σ then r.choose n else 0 := by
          refine Finset.sum_le_sum fun σ hσ => ?_
          rcases (A.filter (· ⊆ σ)).eq_empty_or_nonempty with h0 | ⟨s, hs⟩
          · rw [h0, Finset.card_empty]
            exact Nat.zero_le _
          obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hs
          obtain ⟨v, hvs, hvτ⟩ := Finset.not_disjoint_iff.1 (Finset.mem_filter.1 h3).2
          calc _ ≤ #(σ.powersetCard n) := by
                refine Finset.card_le_card fun t ht => ?_
                obtain ⟨h5, h6⟩ := Finset.mem_filter.1 ht
                exact Finset.mem_powersetCard.2
                  ⟨h6, (SetChain.mem_facesFin.1 (Finset.mem_filter.1 h5).1).2⟩
            _ = if v ∈ σ then r.choose n else 0 := by
                rw [Finset.card_powersetCard, (SetChain.mem_facesFin.1 hσ).2, ite_eq_left (h4 hvs)]
            _ ≤ _ := Finset.single_le_sum (f := fun v => if v ∈ σ then r.choose n else 0)
                (fun _ _ => Nat.zero_le _) hvτ
      _ = _ := by
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.card_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => ?_
          split_ifs <;> simp
  have h3 : ((∑ v ∈ τ, #(F.filter (v ∈ ·)) : ℕ) : ℝ) ≤ #τ * β := by
    push_cast
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun v _ => ?_
    convert hβ v
  rw [h1]
  calc _ ≤ (((∑ v ∈ τ, #(F.filter (v ∈ ·))) * r.choose n : ℕ) : ℝ) / (r.choose n * #F) := by
        gcongr
    _ = ((∑ v ∈ τ, #(F.filter (v ∈ ·)) : ℕ) : ℝ) / #F := by
        rw [Nat.cast_mul, mul_comm _ (r.choose n : ℝ), mul_div_mul_left _ _ hc.ne']
    _ ≤ _ := by gcongr

end Norm

/-! ### The overlap theorem for pure complexes -/

variable {d : ℕ}

open scoped Classical in
/-- **Gromov's topological overlap theorem for pure complexes** in the standard simplex (Theorem 4.1
of arXiv:1407.6303 for the target `ℝ^d`). -/
theorem overlap_of_isExpanding_cx (hd : 0 < d) {c : ℝ} (hc : 0 < c) :
    ∃ δ > (0 : ℝ), ∀ (N : ℕ) (K : Cx N),
      (∀ s ∈ faceSet K, ∃ σ ∈ faceSet K, #σ = d + 1 ∧ s ⊆ σ) →
      (∀ n, 1 ≤ n → n ≤ d → IsExpanding (topNorm (faceSet K) (d + 1)) (faceSet K) n c) →
      ∀ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f K.space →
        ∃ p : Fin d → ℝ, δ * #(SetChain.facesFin (faceSet K) (d + 1)) ≤
          #((SetChain.facesFin (faceSet K) (d + 1)).filter fun σ => p ∈ f '' face σ) := by
  obtain ⟨ε₀, hε₀, μ, hμ, H⟩ := topological_overlap hd (inv_pos.2 hc) one_pos
  refine ⟨min μ (ε₀ / (d + 1)), lt_min hμ (by positivity), fun N K hpure hexp f hf => ?_⟩
  set F := SetChain.facesFin (faceSet K) (d + 1) with hF
  have hFne : F.Nonempty := by
    obtain ⟨σ, hσ, hσd, -⟩ := hpure ∅ (Or.inl rfl)
    exact ⟨σ, SetChain.mem_facesFin.2 ⟨hσ, hσd⟩⟩
  have hF0 : (0 : ℝ) < #F := by exact_mod_cast hFne.card_pos
  by_cases hv : ∃ v, ε₀ / (d + 1) * #F ≤ #(F.filter (v ∈ ·))
  · -- a vertex in many faces
    obtain ⟨v, hv⟩ := hv
    refine ⟨f (Pi.single v 1), (mul_le_mul_of_nonneg_right (min_le_right _ _) hF0.le).trans
      (hv.trans ?_)⟩
    rw [Nat.cast_le]
    refine Finset.card_le_card fun σ hσ => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hσ
    refine Finset.mem_filter.2 ⟨h1, _, ⟨⟨fun u => ?_, by simp⟩, fun u hu => ?_⟩, rfl⟩
    · by_cases h3 : u = v
      · rw [h3, Pi.single_eq_same]
        exact zero_le_one
      · rw [Pi.single_eq_of_ne h3]
    · by_contra h3
      have h4 : u ≠ v := fun h4 => h3 (by rw [h4]; exact h2)
      exact (mem_supp.1 hu) (Pi.single_eq_of_ne h4 _)
  · push Not at hv
    have hfaith := topNorm_faithful hpure
    obtain ⟨p, hp⟩ := H N K (topNorm (faceSet K) (d + 1))
      (topNorm_norm_one _ _ (faceSet_down K) (by omega) hFne)
      (fun n h1 h2 => (hexp n h1 h2).isCofilling hc)
      (fun n h1 h2 => ((hexp n h1 h2).cohomologyVanishes hfaith hc).isCosystolic 1) ε₀ le_rfl
      (fun τ hτ _ n _ hnd => by
        have h1 := topNorm_filter_not_disjoint_le (S := faceSet K) (r := d + 1) (n := n) (by omega)
          (β := ε₀ / (d + 1) * #F) (fun v => by convert (hv v).le) τ hFne
        refine le_trans (le_of_eq ?_) (h1.trans ?_)
        · congr!
        · obtain ⟨σ, -, hσd, hτσ⟩ := hpure τ hτ
          have h2 : (#τ : ℝ) ≤ d + 1 := by
            have := Finset.card_le_card hτσ
            rw [hσd] at this
            exact_mod_cast this
          rw [← hF, div_le_iff₀ hF0]
          calc _ ≤ ((d : ℝ) + 1) * (ε₀ / (d + 1) * #F) := by gcongr
            _ = ε₀ * #F := by field_simp) f hf
    refine ⟨p, ?_⟩
    rw [topNorm_apply_top (Finset.filter_subset _ _), le_div_iff₀ hF0] at hp
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hF0.le).trans hp

open scoped Classical in
/-- **Gromov's topological overlap theorem for pure complexes** (M. Gromov 2010; Theorem 4.1 of
A. Lubotzky, R. Meshulam and S. Mozes, arXiv:1407.6303, for the target `ℝ^d`). For all `d ≥ 1` and
`c > 0` there is `δ > 0` such that the following holds. Let `A` be a finite simplicial complex that
is pure of dimension `d` and a coboundary expander with constant `c` in the degrees `0, …, d - 1`,
that is on the faces with `n` vertices for `1 ≤ n ≤ d`, for the norm that weights each face by the
number of the `d`-faces containing it, divided so that the faces of each dimension have total weight
`1`. Then for every continuous map `f : |A| → ℝ^d` there is a point `p` that lies in the images of
at least `δ f_d(A)` of the `d`-faces. -/
theorem overlap_of_isExpanding (hd : 0 < d) {c : ℝ} (hc : 0 < c) :
    ∃ δ > (0 : ℝ), ∀ (V : Type u) [Fintype V] [DecidableEq V] (A : AbstractSimplicialComplex V),
      A.toPreAbstractSimplicialComplex.IsPure d →
      (∀ n, 1 ≤ n → n ≤ d → IsExpanding
        (topNorm (augFaces A.toPreAbstractSimplicialComplex) (d + 1))
        (augFaces A.toPreAbstractSimplicialComplex) n c) →
      ∀ f : A.Realization → Fin d → ℝ, Continuous f → ∃ p : Fin d → ℝ,
        δ * #((univ : Finset (Finset V)).filter fun σ => σ ∈ A ∧ #σ = d + 1) ≤
          #((univ : Finset (Finset V)).filter fun σ => (σ ∈ A ∧ #σ = d + 1) ∧
            ∃ x : A.Realization, x.1.support ⊆ σ ∧ f x = p) := by
  obtain ⟨δ, hδ, H⟩ := overlap_of_isExpanding_cx hd hc
  refine ⟨δ, hδ, fun V _ inst A hpure hexp f hf => ?_⟩
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨0, ?_⟩
    rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun σ _ hσ => ?_)]
    · simp
    · obtain ⟨v, -⟩ := Finset.card_pos.1 (by omega : 0 < #σ)
      exact hV.elim v
  -- the complex in the standard simplex
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card V = N + 1 :=
    ⟨Fintype.card V - 1, by have := Fintype.card_pos (α := V); omega⟩
  let e : V ≃ Fin (N + 1) := Fintype.equivFinOfCardEq hN
  let K : Cx N :=
    { faces := {s | s.map e.symm.toEmbedding ∈ A}
      nonempty_of_mem := fun s hs => Finset.map_nonempty.1 (A.isRelLowerSet_faces hs).1
      down_closed := fun s hs t hts ht => (A.isRelLowerSet_faces hs).2
        (Finset.map_subset_map.2 hts) (Finset.map_nonempty.2 ht) }
  have hsymm : ∀ s : Finset V, (s.map e.toEmbedding).map e.symm.toEmbedding = s := fun s => by
    ext v
    simp
  have hK : ∀ s : Finset V, s.map e.toEmbedding ∈ faceSet K ↔
      s ∈ augFaces A.toPreAbstractSimplicialComplex := fun s => by
    rw [mem_augFaces, ← Finset.map_eq_empty (f := e.toEmbedding)]
    change _ ∨ (s.map e.toEmbedding).map e.symm.toEmbedding ∈ A ↔ _
    rw [hsymm]
    rfl
  have hKpure : ∀ s ∈ faceSet K, ∃ σ ∈ faceSet K, #σ = d + 1 ∧ s ⊆ σ := by
    have hne : ∃ v : V, True := ⟨hV.some, trivial⟩
    have key : ∀ σ ∈ A, ∃ τ ∈ faceSet K, #τ = d + 1 ∧ σ.map e.toEmbedding ⊆ τ := fun σ hσ => by
      obtain ⟨τ, h1, h2, h3⟩ := PreAbstractSimplicialComplex.isPure_iff.1 hpure σ hσ
      exact ⟨τ.map e.toEmbedding, (hK τ).2 (Or.inr h1), by rw [Finset.card_map, h3],
        Finset.map_subset_map.2 h2⟩
    rintro s (rfl | hs)
    · obtain ⟨τ, h1, h2, -⟩ := key {hV.some} (A.singleton_mem _)
      exact ⟨τ, h1, h2, Finset.empty_subset _⟩
    · obtain ⟨τ, h1, h2, h3⟩ := key _ hs
      refine ⟨τ, h1, h2, fun v hv => h3 ?_⟩
      simpa using hv
  -- the homeomorphism of the polyhedra
  have hmem : ∀ x : A.Realization, (fun i => x.1 (e.symm i)) ∈ K.space := fun x => by
    refine ⟨fun i => Realization.nonneg A x _, ?_, ?_⟩
    · have h1 := Realization.sum_eq_one A x
      rw [Finsupp.sum_fintype _ _ fun _ => rfl] at h1
      rw [← h1]
      exact e.symm.sum_comp fun v => x.1 v
    · change (supp _).map e.symm.toEmbedding ∈ A
      convert support_mem A x
      ext v
      simp [supp]
  have hbij : Function.Bijective fun x : A.Realization =>
      (⟨fun i => x.1 (e.symm i), hmem x⟩ : K.space) := by
    constructor
    · intro x y hxy
      refine Subtype.ext (Finsupp.ext fun v => ?_)
      have h1 := congrFun (congrArg Subtype.val hxy) (e v)
      simpa using h1
    · rintro ⟨y, hy0, hy1, hy2⟩
      let x : V →₀ ℝ := Finsupp.equivFunOnFinite.symm fun v => y (e v)
      have hx : ∀ v, x v = y (e v) := fun v => rfl
      have hxA : x ∈ (standardGeometricComplex A).space :=
        mem_realization_iff.2 ⟨_, hy2, by
          rw [Finset.coe_image]
          refine mem_standardSimplex_iff.2 ⟨fun v => hy0 (e v), ?_, fun v hv => ?_⟩
          · rw [Finsupp.sum_fintype _ _ fun _ => rfl, ← hy1]
            exact e.sum_comp y
          · rw [Finsupp.mem_support_iff, hx] at hv
            rw [Finset.mem_map_equiv, Equiv.symm_symm]
            exact mem_supp.2 hv⟩
      refine ⟨⟨x, hxA⟩, Subtype.ext (funext fun i => ?_)⟩
      change y (e (e.symm i)) = y i
      rw [e.apply_symm_apply]
  have hcont : Continuous fun x : A.Realization =>
      (⟨fun i => x.1 (e.symm i), hmem x⟩ : K.space) :=
    Continuous.subtype_mk (continuous_pi fun i => (continuous_apply (e.symm i)).comp
      (continuous_realization_coe A)) _
  have : CompactSpace A.Realization :=
    A.compactSpace_realization_of_finite_faces (Set.toFinite _)
  let h : A.Realization ≃ₜ K.space :=
    hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
  have hh : ∀ (x : A.Realization) (i : Fin (N + 1)), (h x : Fin (N + 1) → ℝ) i = x.1 (e.symm i) :=
    fun _ _ => rfl
  let f' : (Fin (N + 1) → ℝ) → Fin d → ℝ := fun y =>
    if hy : y ∈ K.space then f (h.symm ⟨y, hy⟩) else 0
  have hf' : ∀ y : K.space, f' y = f (h.symm y) := fun y => dite_eq_left y.2
  obtain ⟨p, hp⟩ := H N K hKpure
    (fun n h1 h2 => (hexp n h1 h2).of_equiv e hK hc.le) f' (by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (hf.comp h.symm.continuous).congr fun y => (hf' y).symm)
  refine ⟨p, ?_⟩
  have hcard : #((univ : Finset (Finset V)).filter fun σ => σ ∈ A ∧ #σ = d + 1) =
      #(SetChain.facesFin (faceSet K) (d + 1)) := by
    refine Finset.card_bij (fun σ _ => σ.map e.toEmbedding) (fun σ hσ => ?_)
      (fun σ _ τ _ h1 => Finset.map_injective _ h1) fun τ hτ => ?_
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hσ
      exact SetChain.mem_facesFin.2 ⟨(hK σ).2 (Or.inr h1), by rw [Finset.card_map, h2]⟩
    · obtain ⟨h1, h2⟩ := SetChain.mem_facesFin.1 hτ
      refine ⟨τ.map e.symm.toEmbedding, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (mem_faceSet_of_nonempty (Finset.card_pos.1 (by omega))).1 h1, by
          rw [Finset.card_map, h2]⟩, ?_⟩
      ext i
      simp
  rw [hcard]
  refine hp.trans ?_
  rw [Nat.cast_le]
  refine Finset.card_le_card_of_injOn (fun τ => τ.map e.symm.toEmbedding) (fun τ hτ => ?_)
    fun σ _ τ _ h1 => Finset.map_injective _ h1
  obtain ⟨h1, y, hy, hyp⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hτ)
  obtain ⟨h2, h3⟩ := SetChain.mem_facesFin.1 h1
  have h4 : τ ∈ K.faces := (mem_faceSet_of_nonempty (Finset.card_pos.1 (by omega))).1 h2
  have hyK : y ∈ K.space := K.face_subset_space h4 hy
  refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
    ⟨h4, by rw [Finset.card_map, h3]⟩, h.symm ⟨y, hyK⟩, fun v hv => ?_, ?_⟩)
  · rw [Finset.mem_map_equiv, Equiv.symm_symm]
    refine hy.2 (mem_supp.2 ?_)
    have h5 := hh (h.symm ⟨y, hyK⟩) (e v)
    rw [h.apply_symm_apply, e.symm_apply_apply] at h5
    change y (e v) = _ at h5
    rw [h5]
    exact Finsupp.mem_support_iff.1 hv
  · rw [← hf' ⟨y, hyK⟩]
    exact hyp

open scoped Pointwise in
open scoped Classical in
/-- **Topological overlap for building-like complexes** (Corollary 4.2 of A. Lubotzky, R. Meshulam
and S. Mozes, arXiv:1407.6303, for the target `ℝ^d`). For all `d ≥ 1` and `a ≥ 1` there is `δ > 0`
such that the following holds. Let `A` be a finite simplicial complex that is pure of dimension `d`,
with a finite group `G` of automorphisms that is transitive on the `d`-faces and with acyclic
carriers `B s τ` as in `isExpanding_of_acyclicCarriers` for the faces `τ` with at most `d` vertices;
each carrier `B s τ` contains at most `a` faces with `|τ| + 1` vertices of each `G`-orbit. Then for
every continuous map `f : |A| → ℝ^d` there is a point `p` that lies in the images of at least `δ
f_d(A)` of the `d`-faces. -/
theorem overlap_of_acyclicCarriers (hd : 0 < d) {a : ℕ} (ha : 0 < a) :
    ∃ δ > (0 : ℝ), ∀ (V : Type u) [Fintype V] [DecidableEq V] (A : AbstractSimplicialComplex V)
      (G : Type v) [Group G] [Fintype G] [MulAction G V] (ι : Type w) [Fintype ι] [Nonempty ι]
      [MulAction G ι] (B : ι → Finset V → Set (Finset V)),
      A.toPreAbstractSimplicialComplex.IsPure d → (∀ g : G, ∀ s ∈ A, g • s ∈ A) →
      (∀ σ ∈ A, ∀ σ' ∈ A, #σ = d + 1 → #σ' = d + 1 → ∃ g : G, g • σ = σ') →
      (∀ s, ∀ τ, (τ = ∅ ∨ τ ∈ A) → #τ ≤ d →
        (∀ η ∈ B s τ, η = ∅ ∨ η ∈ A) ∧ τ ∈ B s τ ∧ (∀ σ ⊆ τ, B s σ ⊆ B s τ) ∧
        (∀ g : G, ∀ η ∈ B s τ, g • η ∈ B (g • s) (g • τ)) ∧ CohomologyVanishes (B s τ) #τ ∧
        ∀ η ∈ A, ∀ P : Finset (Finset V),
          (∀ θ ∈ P, #θ = #τ + 1 ∧ θ ∈ B s τ ∧ ∃ g : G, g • η = θ) → #P ≤ a) →
      ∀ f : A.Realization → Fin d → ℝ, Continuous f → ∃ p : Fin d → ℝ,
        δ * #((univ : Finset (Finset V)).filter fun σ => σ ∈ A ∧ #σ = d + 1) ≤
          #((univ : Finset (Finset V)).filter fun σ => (σ ∈ A ∧ #σ = d + 1) ∧
            ∃ x : A.Realization, x.1.support ⊆ σ ∧ f x = p) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  obtain ⟨δ, hδ, H⟩ := overlap_of_isExpanding (d := d) hd (c := 1 / (2 ^ (d + 1) * a))
    (by positivity)
  refine ⟨δ, hδ, fun V _ _ A G _ _ _ ι _ _ _ B hpure hG htrans hB f hf => ?_⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨0, ?_⟩
    rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun σ _ hσ => ?_)]
    · simp
    · obtain ⟨v, -⟩ := Finset.card_pos.1 (by omega : 0 < #σ)
      exact hV.elim v
  refine H V A hpure (fun n h1 h2 => ?_) f hf
  have hmem : ∀ s, s ∈ augFaces A.toPreAbstractSimplicialComplex ↔ s = ∅ ∨ s ∈ A :=
    fun s => mem_augFaces
  have hne : ∀ s, (s = ∅ ∨ s ∈ A) → 0 < #s → s ∈ A := fun s hs h0 =>
    hs.resolve_left (Finset.card_pos.1 h0).ne_empty
  have key := isExpanding_of_acyclicCarriers (G := G)
    (S := augFaces A.toPreAbstractSimplicialComplex) (n := n) (r := d + 1) (a := a)
    augFaces_down (fun s hs => ?_) (fun g s hs => ?_)
    (fun σ hσ σ' hσ' h3 h4 => htrans σ (hne σ ((hmem σ).1 hσ) (by omega)) σ'
      (hne σ' ((hmem σ').1 hσ') (by omega)) h3 h4) B
    (fun s τ hτ hτn η hη => (hmem η).2 ((hB s τ ((hmem τ).1 hτ) (hτn.trans h2)).1 η hη))
    (fun s τ hτ hτn => (hB s τ ((hmem τ).1 hτ) (hτn.trans h2)).2.1)
    (fun s τ hτ hτn => (hB s τ ((hmem τ).1 hτ) (hτn.trans h2)).2.2.1)
    (fun g s τ hτ hτn => (hB s τ ((hmem τ).1 hτ) (hτn.trans h2)).2.2.2.1 g)
    (fun s τ hτ hτn => (hB s τ ((hmem τ).1 hτ) (hτn.trans h2)).2.2.2.2.1) ha
    (fun s τ hτ hτn η hη hηn P hP =>
      (hB s τ ((hmem τ).1 hτ) (hτn.le.trans h2)).2.2.2.2.2 η
        (hne η ((hmem η).1 hη) (by omega)) P fun θ hθ => by
          obtain ⟨h3, g, h4⟩ := hP θ hθ
          exact ⟨by rw [← h4, Finset.card_smul_finset, hηn, hτn], h3, g, h4⟩)
  · refine key.mono (one_div_le_one_div_of_le ?_ ?_)
    · have h4 : (0 : ℝ) < (d + 1).choose (n + 1) := by exact_mod_cast Nat.choose_pos (by omega)
      positivity
    · gcongr
      exact_mod_cast Nat.choose_le_two_pow _ _
  · obtain ⟨σ, h3, h4, h5⟩ : ∃ σ ∈ A, s ⊆ σ ∧ #σ = d + 1 := by
      rcases (hmem s).1 hs with rfl | h
      · obtain ⟨σ, h3, -, h5⟩ := PreAbstractSimplicialComplex.isPure_iff.1 hpure {hV.some}
          (A.singleton_mem _)
        exact ⟨σ, h3, Finset.empty_subset _, h5⟩
      · exact PreAbstractSimplicialComplex.isPure_iff.1 hpure s h
    exact ⟨σ, (hmem σ).2 (Or.inr h3), h5, h4⟩
  · rcases (hmem s).1 hs with rfl | h
    · exact (hmem _).2 (Or.inl (Finset.smul_finset_empty g))
    · exact (hmem _).2 (Or.inr (hG g s h))

/-! ### Buildings -/

open Coxeter

open scoped Classical in
/-- **Topological overlap for finite buildings** (compare Corollary 4.2 of arXiv:1407.6303, with the
target `ℝ^d`). For a finite Coxeter group with `d + 1 ≥ 2` generators there is `δ > 0` such that for
every finite building of this type with a finite group of isometries that is transitive on the
chambers, and for every continuous map from the polyhedron of the building to `ℝ^d`, at least the
fraction `δ` of the chambers have images with a common point. -/
theorem overlap_building {T W : Type*} [Group W] {M : CoxeterMatrix T} (cs : CoxeterSystem M W)
    [Fintype T] [Finite W] (hd : 0 < d) (hT : Fintype.card T = d + 1) :
    ∃ δ > (0 : ℝ), ∀ (C : Type u) [Fintype C] [Nonempty C] (b : Building cs C) (G : Type v)
      [Group G] [Finite G] [MulAction G C],
      (∀ (g : G) (c c' : C), b.dist (g • c) (g • c') = b.dist c c') →
      (∀ c c' : C, ∃ g : G, g • c = c') →
      ∀ f : b.complex.Realization → Fin d → ℝ, Continuous f → ∃ p : Fin d → ℝ,
        δ * Fintype.card C ≤ #((univ : Finset C).filter fun c =>
          ∃ x : b.complex.Realization, x.1.support ⊆ b.facet c ∧ f x = p) := by
  have hW : (0 : ℝ) < Nat.card W := by exact_mod_cast Nat.card_pos
  have hbin : ∀ n, 1 ≤ n → n ≤ d → ((d + 1).choose (n + 1) : ℝ) ≤ 2 ^ (d + 1) := fun n _ _ => by
    exact_mod_cast Nat.choose_le_two_pow _ _
  obtain ⟨δ, hδ, H⟩ := overlap_of_isExpanding (d := d) hd
    (c := 1 / (2 ^ (d + 1) * Nat.card W)) (by positivity)
  refine ⟨δ, hδ, fun C _ _ b G _ _ _ hiso htrans f hf => ?_⟩
  have := Fintype.ofFinite G
  have hfin : Finite (BuildingVertex b) := inferInstance
  have := Fintype.ofFinite (BuildingVertex b)
  obtain ⟨p, hp⟩ := H (BuildingVertex b) b.complex (b.isPure_complex hT) (fun n h1 h2 => by
    have h3 := isExpanding_building b hiso htrans (n := n) (by omega)
    rw [hT, buildingFaces_eq_augFaces] at h3
    refine h3.mono ?_
    have h4 : (0 : ℝ) < (d + 1).choose (n + 1) := by exact_mod_cast Nat.choose_pos (by omega)
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (hbin n h1 h2) hW.le)) f hf
  refine ⟨p, ?_⟩
  -- the faces with `d + 1` vertices are the chambers
  have himg : ∀ P : Finset (BuildingVertex b) → Prop,
      #((univ : Finset (Finset (BuildingVertex b))).filter fun σ =>
        (σ ∈ b.complex ∧ #σ = d + 1) ∧ P σ) =
      #((univ : Finset C).filter fun c => P (b.facet c)) := by
    intro P
    symm
    refine Finset.card_bij (fun c _ => b.facet c) (fun c hc => ?_)
      (fun c _ c' _ h1 => b.facet_injective h1) fun σ hσ => ?_
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (ChamberSystem.mem_complex_and_card_iff hT).2 ⟨c, rfl⟩, (Finset.mem_filter.1 hc).2⟩
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hσ
      obtain ⟨c, rfl⟩ := (ChamberSystem.mem_complex_and_card_iff hT).1 h1
      exact ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, rfl⟩
  have h5 := himg fun _ => True
  simp only [and_true, Finset.filter_true, Finset.card_univ] at h5
  rw [h5, himg] at hp
  exact hp

/-! ### Flags of subspaces -/

open scoped Classical in
/-- **Topological overlap for complete flags** (M. Gromov 2010; the case of the general linear group
in Corollary 4.2 of arXiv:1407.6303, with the target `ℝ^d`). For every `d ≥ 1` there is `δ > 0` such
that for every finite field `k` and every continuous map `f` from the polyhedron of the complex of
flags of subspaces of `k ^ (d + 2)`, different from `0` and the whole space, to `ℝ^d` there is a
point `p` that lies in the images of at least the fraction `δ` of the complete flags. -/
theorem overlap_flags (hd : 0 < d) :
    ∃ δ > (0 : ℝ), ∀ (k : Type u) [Field k] [Finite k] [Fintype (ProperSubspace k (d + 2))],
      ∀ f : (orderComplex (ProperSubspace k (d + 2))).Realization → Fin d → ℝ, Continuous f →
        ∃ p : Fin d → ℝ,
        δ * #((univ : Finset (Finset (ProperSubspace k (d + 2)))).filter
            fun s : Finset _ => IsChain (· ≤ ·) (s : Set (ProperSubspace k (d + 2))) ∧
              #s = d + 1) ≤
          #((univ : Finset (Finset (ProperSubspace k (d + 2)))).filter
            fun s : Finset _ => (IsChain (· ≤ ·) (s : Set (ProperSubspace k (d + 2))) ∧
              #s = d + 1) ∧ ∃ x : (orderComplex (ProperSubspace k (d + 2))).Realization,
                x.1.support ⊆ s ∧ f x = p) := by
  have hbin : ∀ n, ((d + 1).choose (n + 1) : ℝ) ≤ 2 ^ (d + 1) := fun n => by
    exact_mod_cast Nat.choose_le_two_pow _ _
  obtain ⟨δ, hδ, H⟩ := overlap_of_isExpanding (d := d) hd
    (c := 1 / (2 ^ (d + 1) * (d + 2).factorial)) (by positivity)
  refine ⟨δ, hδ, fun k _ _ _ f hf => ?_⟩
  set P := ProperSubspace k (d + 2) with hP
  have hmem : ∀ s : Finset P, #s = d + 1 → (s ∈ orderComplex P ↔
      IsChain (· ≤ ·) (s : Set P)) := fun s hs => by
    rw [mem_orderComplex_iff]
    exact and_iff_right (Finset.card_pos.1 (by omega))
  have haug : augFaces (orderComplex P).toPreAbstractSimplicialComplex =
      {s : Finset P | IsChain (· ≤ ·) (s : Set P)} := by
    ext s
    rw [mem_augFaces, Set.mem_ofPred_eq]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · rw [or_iff_right hs.ne_empty]
      exact ⟨fun h => (mem_orderComplex_iff.1 h).2, fun h => mem_orderComplex_iff.2 ⟨hs, h⟩⟩
  have hpure : (orderComplex P).toPreAbstractSimplicialComplex.IsPure d := by
    refine PreAbstractSimplicialComplex.isPure_iff.2 fun s hs => ?_
    obtain ⟨g, hg⟩ := exists_glSubspace_eq (k := k) (m := d + 2) (mem_orderComplex_iff.1 hs).2
    have hcard : #((univ : Finset (Fin (d + 2 - 1))).image fun i => glSubspace (k := k) i g) =
        d + 1 := by
      rw [Finset.card_image_of_injective _ fun i j hij => ((glSubspace_eq_iff i j g g).1 hij).1,
        Finset.card_univ, Fintype.card_fin]
      rfl
    refine ⟨univ.image fun i => glSubspace i g, mem_orderComplex_iff.2
      ⟨Finset.card_pos.1 (by omega), ?_⟩, fun p hp => ?_, hcard⟩
    · intro x hx y hy _
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact glSubspace_le_or_le g i j
    · obtain ⟨i, hi⟩ := hg p hp
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
  obtain ⟨p, hp⟩ := H P (orderComplex P) hpure (fun n h1 h2 => by
    rw [haug]
    refine (isExpanding_glBuilding k (d + 2) (n := n) (by omega)).mono ?_
    have h4 : (0 : ℝ) < (d + 1).choose (n + 1) := by exact_mod_cast Nat.choose_pos (by omega)
    exact one_div_le_one_div_of_le (mul_pos h4 (by positivity)) (by gcongr; exact hbin n)) f hf
  refine ⟨p, ?_⟩
  have h5 : ∀ s : Finset P, (s ∈ orderComplex P ∧ #s = d + 1) ↔
      (IsChain (· ≤ ·) (s : Set P) ∧ #s = d + 1) := fun s =>
    ⟨fun h => ⟨(hmem s h.2).1 h.1, h.2⟩, fun h => ⟨(hmem s h.2).2 h.1, h.2⟩⟩
  simp only [h5] at hp
  convert hp

end TopComb.Expansion
