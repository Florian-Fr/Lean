module

public import FanCovering.LabelingComplex
public import TopComb.Index.TopologicalHall
public import TopComb.Connectivity.CliqueConn

@[expose] public section

/-!
# Colorful faces and the topological Hall theorem: Section 4 of arXiv:2509.07247

* Corollary 4.6(iii) with the labeling complex `Λ(Σ, f)`: an equivariant map
  `S^{d−1} → |Λ(Σ, f)|` for a labeling `f : V → [d]` gives a face of `Σ` with all `d` labels
  (`TopComb.LabelingComplex.exists_image_eq_univ_of_map`, which applies the Borsuk–Ulam theorem
  to the differences of the label weights).
* Lemma 4.9: if the subcomplexes induced on the labels in `A` are `(|A| − 2)`-connected, there
  is an equivariant map `Sᵈ → |Λ(Σ, f)|`
  (`TopComb.TopologicalHall.exists_equivariant_map_of_hallCondition`, built face by face on the
  boundary of the crosspolytope).
* Theorem 4.4 (topological Hall theorem): Lemma 4.9 and Corollary 4.6(iii).
* Lemma 4.11: Meshulam's theorem for flag complexes
  (`TopComb.isConnBelow_cliqueCx_meshulam`) and its consequence for matching complexes of
  families of large width.
* Theorem 4.10 (Aharoni–Haxell): Theorem 4.4 for the matching complex of the labeled sets.
-/

noncomputable section

open Set TopComb TopComb.Examples TopologicalSpace

namespace FanCovering

/-- **Corollary 4.6(iii).** Let `Σ` be a simplicial complex with vertex labeling
`f : V → [d]` (here `d = e + 1`) such that there is a map `S^{d−1} → |Λ(Σ, f)|` that is
equivariant for the exchange `(v, +1) ↔ (v, −1)`, in barycentric coordinates. Then there is a
face `σ` of `Σ` with `f(σ) = [d]`. Corollary 4.6(iii) of arXiv:2509.07247, with `Λ(Σ, f)` in
place of `Λ₀(Σ, f)`. -/
theorem corollary_4_6_iii {V : Type*} [Fintype V] {e : ℕ} (K : AbstractSimplicialComplex V)
    (f : V → Fin (e + 1)) (g : C(Sphere e, (labelingComplex K f).Realization))
    (hg : ∀ y l, (g (-y)).1 l = (g y).1 l.swap) :
    ∃ σ ∈ K, σ.image f = Finset.univ :=
  LabelingComplex.exists_image_eq_univ_of_map K f g hg

/-- **Lemma 4.9.** Let `Σ` be a simplicial complex on a finite set `V` with vertex labeling
`f : V → [d + 1]` such that for every nonempty `A ⊆ [d + 1]` the subcomplex of `Σ` induced on
`f⁻¹(A)` is `(|A| − 2)`-connected. Then there is a map `Sᵈ → |Λ(Σ, f)|` that is equivariant for
the exchange `(v, +1) ↔ (v, −1)`, in barycentric coordinates. Lemma 4.9 of arXiv:2509.07247. -/
theorem lemma_4_9 {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (K : AbstractSimplicialComplex V) (f : V → Fin (d + 1))
    (hK : ∀ A : Finset (Fin (d + 1)), A.Nonempty →
      IsConnBelow (A.card - 1) (Nerve.Poly
        (Nerve.fullSub K.toPreAbstractSimplicialComplex (f ⁻¹' A)))) :
    ∃ g : C(Sphere d, (labelingComplex K f).Realization),
      ∀ y l, (g (-y)).1 l = (g y).1 l.swap :=
  TopologicalHall.exists_equivariant_map_of_hallCondition K f hK

/-- **Theorem 4.4 (topological Hall theorem; Aharoni–Haxell, Meshulam).** Let `Σ` be a
simplicial complex on a finite set `V` with vertex labeling `f : V → [d]` (here `d = e + 1`) such
that for every nonempty `A ⊆ [d]` the subcomplex of `Σ` induced on `f⁻¹(A)` is
`(|A| − 2)`-connected. Then there is a face `σ` of `Σ` with `f(σ) = [d]`. Theorem 4.4 of
arXiv:2509.07247, derived as in the paper from Lemma 4.9 and Corollary 4.6(iii). -/
theorem theorem_4_4 {V : Type} [Fintype V] [DecidableEq V] {e : ℕ}
    (K : AbstractSimplicialComplex V) (f : V → Fin (e + 1))
    (hK : ∀ A : Finset (Fin (e + 1)), A.Nonempty →
      IsConnBelow (A.card - 1) (Nerve.Poly
        (Nerve.fullSub K.toPreAbstractSimplicialComplex (f ⁻¹' A)))) :
    ∃ σ ∈ K, σ.image f = Finset.univ := by
  obtain ⟨g, hg⟩ := lemma_4_9 K f hK
  exact corollary_4_6_iii K f g hg

/-! ### Width, flag complexes and Theorem 4.10 -/

/-- The width `w(F)` of a family of sets (Section 4.2 of arXiv:2509.07247): the least number of
members of `F` that every member of `F` meets (`⊤` if there is no such finite choice). -/
def width {α : Type*} (F : Set (Set α)) : ℕ∞ :=
  ⨅ (T : Finset (Set α)) (_ : ↑T ⊆ F) (_ : ∀ A ∈ F, ∃ B ∈ T, (A ∩ B).Nonempty), (T.card : ℕ∞)

theorem width_le {α : Type*} {F : Set (Set α)} (T : Finset (Set α)) (hT : ↑T ⊆ F)
    (hcov : ∀ A ∈ F, ∃ B ∈ T, (A ∩ B).Nonempty) : width F ≤ T.card :=
  iInf₂_le_of_le T hT (iInf_le_of_le hcov le_rfl)

/-- The disjointness graph of an indexed family of sets: distinct indices are adjacent if their
sets are disjoint. Its clique complex is the matching complex. -/
def disjGraph {V α : Type*} (B : V → Set α) : SimpleGraph V where
  Adj u v := u ≠ v ∧ Disjoint (B u) (B v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Lemma 4.11**, first part (Meshulam). Let `Σ` be the flag complex of a graph `Γ` on a finite
vertex set `W`, and let `k ≥ 2`. If every set of at most `2k − 2` vertices of `W` has a common
neighbor in `W`, then `Σ` is `(k − 2)`-connected. Lemma 4.11 of arXiv:2509.07247. -/
theorem lemma_4_11 {β : Type} (Γ : SimpleGraph β) (W : Finset β) {k : ℕ} (hk : 2 ≤ k)
    (h : ∀ S ⊆ W, S.card ≤ 2 * k - 2 → ∃ x ∈ W, ∀ v ∈ S, Γ.Adj x v) :
    IsConnBelow (k - 1) (Nerve.Poly (CliqueConn.cliqueCx Γ ↑W)) := by
  classical
  have hm := isConnBelow_cliqueCx_meshulam (Γ := Γ) (2 * k - 2) W fun S hS hc => by
    obtain ⟨x, hx, hadj⟩ := h S hS hc
    exact ⟨x, CliqueConn.mem_commonNbhd.2 ⟨hx, hadj⟩⟩
  rwa [show (2 * k - 2) / 2 = k - 1 by omega] at hm

/-- The matching complex of a family on a set `W` of indices, for families of width at least
`2k − 1`, is `(k − 2)`-connected (also for `k = 1`: then it is nonempty). -/
theorem isConnBelow_cliqueCx_disjGraph {V α : Type} (B : V → Set α) (W : Finset V) {k : ℕ}
    (hk : 1 ≤ k) (hw : ((2 * k - 1 : ℕ) : ℕ∞) ≤ width (B '' ↑W)) :
    IsConnBelow (k - 1) (Nerve.Poly (CliqueConn.cliqueCx (disjGraph B) ↑W)) := by
  classical
  -- the family is nonempty
  obtain ⟨x₀, hx₀⟩ : W.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have h3 : ((2 * k - 1 : ℕ) : ℕ∞) ≤ ((0 : ℕ) : ℕ∞) := by
      simpa using hw.trans (width_le ∅ (by simp) (by simp))
    have := ENat.natCast_le_natCast.1 h3
    omega
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · rw [show k - 1 = 0 by omega, isConnBelow_zero]
    exact CliqueConn.nonempty_poly_cliqueCx (Finset.mem_coe.2 hx₀)
  by_cases hempty : ∃ v ∈ W, B v = ∅
  · -- a vertex with the empty set is a cone point
    obtain ⟨v, hv, hBv⟩ := hempty
    exact isConnBelow_poly_of_isCone ⊤ (PreAbstractSimplicialComplex.le_top _)
      (CliqueConn.isCone_cliqueCx (Finset.mem_coe.2 hv) fun x _ hxv =>
        show x ≠ v ∧ Disjoint (B x) (B v) from ⟨hxv, by rw [hBv]; exact disjoint_bot_right⟩) _
  push Not at hempty
  refine lemma_4_11 (disjGraph B) W hk2 fun S hS hc => ?_
  by_contra hno
  push Not at hno
  -- the sets of `S` meet every member of the family
  have hcov : ∀ A ∈ B '' ↑W, ∃ C ∈ S.image B, (A ∩ C).Nonempty := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, hv, hnadj⟩ := hno x hx
    refine ⟨B v, Finset.mem_image_of_mem B hv, ?_⟩
    by_cases hxv : x = v
    · subst hxv
      rw [Set.inter_self]
      exact hempty x hx
    · exact Set.not_disjoint_iff_nonempty_inter.1 fun hd => hnadj ⟨hxv, hd⟩
  have h1 := hw.trans (width_le _ (fun _ hC => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hC
    exact ⟨v, hS hv, rfl⟩) hcov)
  have h2 := Finset.card_image_le (s := S) (f := B)
  have h3 : ((2 * k - 1 : ℕ) : ℕ∞) ≤ ((S.card : ℕ) : ℕ∞) := h1.trans (by exact_mod_cast h2)
  have := ENat.natCast_le_natCast.1 h3
  omega

/-- **Lemma 4.11**, second part: if a finite family of sets `F` (indexed by `V`) has width
`w(F) ≥ 2k − 1` and `k ≥ 2`, then its matching complex `M(F)` is `(k − 2)`-connected. Lemma 4.11
of arXiv:2509.07247. -/
theorem lemma_4_11_matching {V α : Type} [Fintype V] (B : V → Set α) {k : ℕ} (hk : 2 ≤ k)
    (hw : ((2 * k - 1 : ℕ) : ℕ∞) ≤ width (Set.range B)) :
    IsConnBelow (k - 1) (matchingComplex B).Realization := by
  classical
  have hP : (matchingComplex B).toPreAbstractSimplicialComplex =
      CliqueConn.cliqueCx (disjGraph B) ↑(Finset.univ : Finset V) := by
    refine SetLike.ext fun t => ?_
    change t ∈ matchingComplex B ↔ _
    rw [mem_matchingComplex, CliqueConn.mem_cliqueCx]
    simp only [Finset.coe_univ, Set.subset_univ, true_and, SimpleGraph.IsClique]
    exact and_congr_right fun _ => ⟨fun h u hu v hv huv => ⟨huv, h hu hv huv⟩,
      fun h u hu v hv huv => (h hu hv huv).2⟩
  refine (IsConnBelow.homeomorph_iff (Nerve.realizationHomeomorph _) _).2 ?_
  rw [hP]
  refine isConnBelow_cliqueCx_disjGraph B _ (by omega) ?_
  rwa [Finset.coe_univ, Set.image_univ]

/-- **Theorem 4.10 (Aharoni–Haxell).** Let `F₁, …, F_d` be finite families of sets with
`w(⋃_{i ∈ I} Fᵢ) ≥ 2|I| − 1` for all `I ⊆ [d]`. Then there is a system of disjoint
representatives `A₁ ∈ F₁, …, A_d ∈ F_d`. Theorem 4.10 of arXiv:2509.07247, derived as in the
paper from Theorem 4.4 and Lemma 4.11. -/
theorem theorem_4_10 {α : Type} {d : ℕ} (F : Fin d → Set (Set α)) (hfin : ∀ i, (F i).Finite)
    (hw : ∀ I : Finset (Fin d), ((2 * I.card - 1 : ℕ) : ℕ∞) ≤ width (⋃ i ∈ I, F i)) :
    ∃ A : Fin d → Set α, (∀ i, A i ∈ F i) ∧ Pairwise fun i j => Disjoint (A i) (A j) := by
  classical
  rcases d with _ | e
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  -- the labeled sets as vertices
  let V := Σ i : Fin (e + 1), F i
  have : Finite V := @Finite.instSigma _ _ _ fun i => (hfin i).to_subtype
  let : Fintype V := Fintype.ofFinite V
  let B : V → Set α := fun v => v.2.1
  let f : V → Fin (e + 1) := fun v => v.1
  have hK : ∀ I : Finset (Fin (e + 1)), I.Nonempty → IsConnBelow (I.card - 1)
      (Nerve.Poly (Nerve.fullSub (matchingComplex B).toPreAbstractSimplicialComplex
        (f ⁻¹' I))) := by
    intro I hI
    have hind : Nerve.fullSub (matchingComplex B).toPreAbstractSimplicialComplex (f ⁻¹' I) =
        CliqueConn.cliqueCx (disjGraph B) ↑(Finset.univ.filter fun v => f v ∈ I) := by
      refine SetLike.ext fun t => ?_
      rw [Nerve.mem_fullSub, CliqueConn.mem_cliqueCx]
      change (t ∈ matchingComplex B ∧ _) ↔ _
      rw [mem_matchingComplex]
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, SimpleGraph.IsClique]
      constructor
      · rintro ⟨⟨hne, hp⟩, hsub⟩
        exact ⟨hne, hsub, fun u hu v hv huv => ⟨huv, hp hu hv huv⟩⟩
      · rintro ⟨hne, hsub, hp⟩
        exact ⟨⟨hne, fun u hu v hv huv => (hp hu hv huv).2⟩, hsub⟩
    have himg : B '' ↑(Finset.univ.filter fun v => f v ∈ I) = ⋃ i ∈ I, F i := by
      ext A
      simp only [Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨⟨i, A, hA⟩, hi, rfl⟩
        exact ⟨i, hi, hA⟩
      · rintro ⟨i, hi, hA⟩
        exact ⟨⟨i, A, hA⟩, hi, rfl⟩
    rw [hind]
    refine isConnBelow_cliqueCx_disjGraph B _ hI.card_pos ?_
    rw [himg]
    exact hw I
  obtain ⟨σ, hσ, himage⟩ := theorem_4_4 (matchingComplex B) f hK
  have hrep : ∀ i, ∃ v ∈ σ, f v = i := fun i => by
    have := Finset.mem_univ i
    rw [← himage] at this
    simpa using Finset.mem_image.1 this
  choose v hvσ hvf using hrep
  refine ⟨fun i => B (v i), fun i => ?_, fun i j hij => ?_⟩
  · have key : ∀ w : V, w.1 = i → w.2.1 ∈ F i := by
      rintro ⟨j, A, hA⟩ rfl
      exact hA
    exact key (v i) (hvf i)
  · have hne : v i ≠ v j := fun h => hij (by rw [← hvf i, ← hvf j, h])
    exact (mem_matchingComplex.1 hσ).2 (hvσ i) (hvσ j) hne

end FanCovering
