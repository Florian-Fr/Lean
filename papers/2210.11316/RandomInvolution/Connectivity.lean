module

public import RandomInvolution.Defs
public import TopComb.Connectivity.CliqueConn

@[expose] public section

/-!
# Lemma 12 and Claim 14: connectivity of `Z̃(G)` from common neighbours

§4 of arXiv:2210.11316, deterministic part.

* `ztGraph G`: the graph of `Z̃(G)` on the signed vertices `V ⊕ V` (`v⁺ = Sum.inl v`,
  `v⁻ = Sum.inr v`); its clique complex is the flag complex `Z̃(G)` (`cliqueCx_ztGraph`).
* `antipodal a b`: `b` is the antipode of `a`; a set is admissible
  (`TopComb.NerveConn.Adm antipodal`) when it contains no antipodal pair. Antipodal vertices are
  not adjacent and have no common neighbour in `Z̃(G)`.
* `ztildeHomeomorph G`: the coordinate model `Ztilde G ⊂ ℝ^{V ⊕ V}` of the package is homeomorphic
  to the polyhedron of the clique complex of `ztGraph G`.
* `lemma_12`: **Lemma 12.** If every admissible set of at most `2d + 1` vertices of `Z̃(G)` has a
  common neighbour, the common link `lk(v₁) ∩ ⋯ ∩ lk(v_{2d})` of every admissible set of `2d`
  vertices is path-connected, and `Z̃(G)` has at least `2d + 4` vertices, then `|Z̃(G)|` is
  `d`-connected. `lemma_12_exact` is the printed form, with sets of exactly `2d + 1` vertices,
  for `d ≥ 1` and `|V| ≥ 2d + 1`; `isNConnected_Ztilde_of_connected` takes the common
  neighbourhood graphs to be connected (the form in which Lemma 16 supplies the hypothesis).
* `claim_14`: **Claim 14.** An induced subcomplex of the deleted join of a simplex with at least
  `2d + 4` vertices is `d`-connected.

The topology is in `TopComb.Connectivity.CliqueConn` (Meshulam's theorem, Kahle's Lemma 4.2 in the
symmetric form of Lemma 12) and `TopComb.Connectivity.NerveConn` (the case of Björner's nerve
theorem, Theorem 13, that these proofs use). The common link of a set `S` of vertices of a flag
complex is the clique complex of the common neighbourhood `commonNbhd (ztGraph G) univ S`.
-/

noncomputable section

open Finset TopComb TopComb.NerveConn TopComb.CliqueConn TopologicalSpace
open AbstractSimplicialComplex

namespace RandomInvolution

variable {V : Type} (G : SimpleGraph V)

/-- The graph of `Z̃(G) = Ḡ^{*2}_{Δ̄}`: distinct signed vertices related by `sepRel G`. -/
def ztGraph : SimpleGraph (Signed.Label V) where
  Adj a b := a ≠ b ∧ sepRel G a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, (sepData G).symm _ _ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `b` is the antipode of `a` (`v⁺ ↔ v⁻`). -/
def antipodal (a b : Signed.Label V) : Prop := b = Signed.flip V a

instance [DecidableEq V] : DecidableRel (antipodal (V := V)) :=
  fun a b => inferInstanceAs (Decidable (b = Signed.flip V a))

theorem antiRel_antipodal : AntiRel (antipodal (V := V)) where
  symm a b h := by
    rw [antipodal] at h ⊢
    rw [h, Signed.twice]
  irrefl a h := by
    cases a <;> simp [antipodal] at h
  unique _ _ _ h h' := h.trans h'.symm

variable {G}

theorem not_adj_of_antipodal {u v : Signed.Label V} (h : antipodal u v) :
    ¬ (ztGraph G).Adj u v := by
  rw [antipodal] at h
  subst h
  cases u <;> simp [ztGraph, sepRel]

theorem not_adj_and_adj_of_antipodal {u v x : Signed.Label V} (h : antipodal u v) :
    ¬ ((ztGraph G).Adj x u ∧ (ztGraph G).Adj x v) := by
  rw [antipodal] at h
  subst h
  rcases u with u | u <;> rcases x with x | x <;>
    simp only [ztGraph, sepRel, Signed.flip, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
      ne_eq, reduceCtorEq, not_false_eq_true, true_and, Sum.inl.injEq, Sum.inr.injEq] <;> tauto

variable (G)

/-- The flag complex `Z̃(G)` of the package is the clique complex of `ztGraph G`. -/
theorem cliqueCx_ztGraph :
    (FlagComplex.complex (sepData G) (sepData_refl G)).toPreAbstractSimplicialComplex =
      cliqueCx (ztGraph G) Set.univ := by
  refine SetLike.ext fun σ => ?_
  change (σ.Nonempty ∧ ∀ i ∈ σ, ∀ j ∈ σ, sepRel G i j) ↔ _
  rw [mem_cliqueCx]
  refine and_congr_right fun _ => ⟨fun h => ⟨Set.subset_univ _, fun i hi j hj hij =>
    ⟨hij, h i hi j hj⟩⟩, fun h i hi j hj => ?_⟩
  by_cases hij : i = j
  · subst hij
    exact sepData_refl G i
  · exact (h.2 hi hj hij).2

variable [Fintype V]

/-- The coordinate model `Ztilde G` is the image of the realization of the flag complex. -/
theorem Ztilde_eq_range :
    Ztilde G = Set.range fun x : (FlagComplex.complex (sepData G) (sepData_refl G)).Realization =>
      (x.1 : Signed.Label V → ℝ) := by
  classical
  set K := FlagComplex.complex (sepData G) (sepData_refl G)
  ext p
  constructor
  · intro hp
    let σ : Finset (Signed.Label V) := Finset.univ.filter (fun i => p i ≠ 0)
    have hne : σ.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      have hs := hp.1.2
      simp only [ne_eq, Finset.mem_univ, true_implies, not_not] at h
      simp [h] at hs
    have hσ : σ ∈ K := ⟨hne, fun i hi j hj =>
      hp.2 i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2⟩
    let y : Signed.Label V →₀ ℝ := Finsupp.equivFunOnFinite.symm p
    have hy : y ∈ convexHull ℝ ((σ.image fun v => Finsupp.single v (1 : ℝ) :
        Finset (Signed.Label V →₀ ℝ)) : Set (Signed.Label V →₀ ℝ)) := by
      rw [Finset.coe_image, mem_standardSimplex_iff]
      refine ⟨fun v => hp.1.1 v, ?_, fun v hv => ?_⟩
      · rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact hp.1.2
      · simpa [σ, y] using hv
    refine ⟨faceInclusion _ ⟨σ, hσ⟩ ⟨y, by convert hy⟩, ?_⟩
    ext i
    simp [y]
  · rintro ⟨x, rfl⟩
    refine ⟨⟨fun i => Realization.nonneg K x i, ?_⟩, fun i j hi hj => ?_⟩
    · have h := Realization.sum_eq_one K x
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    · have hs := support_mem K x
      exact hs.2 i (Finsupp.mem_support_iff.2 hi) j (Finsupp.mem_support_iff.2 hj)

/-- `|Z̃(G)|`, in the coordinate model of the package, is homeomorphic to the polyhedron of the
clique complex of `ztGraph G`. -/
def ztildeHomeomorph : Ztilde G ≃ₜ Nerve.Poly (cliqueCx (ztGraph G) Set.univ) :=
  (Homeomorph.setCongr (Ztilde_eq_range G)).trans
    (((FlagComplex.complex (sepData G) (sepData_refl G)).realizationHomeomorphRange
      (Set.toFinite _)).symm.trans
      ((Nerve.realizationHomeomorph _).trans (Nerve.congrHomeomorph (cliqueCx_ztGraph G))))

/-- `|Z̃(G)|` is `d`-connected iff the polyhedron of the clique complex of `ztGraph G` is
`IsConnBelow (d + 1)`. -/
theorem isNConnected_Ztilde_iff (d : ℕ) :
    IsNConnected d (Ztilde G) ↔
      IsConnBelow (d + 1) (Nerve.Poly (cliqueCx (ztGraph G) Set.univ)) := by
  rw [← isConnBelow_succ_iff_isNConnected']
  exact IsConnBelow.homeomorph_iff (ztildeHomeomorph G) _

variable [DecidableEq V]

/-- **Lemma 12** of arXiv:2210.11316. Suppose that every set of at most `2d + 1` vertices of
`Z̃(G)` without an antipodal pair has a common neighbour, that for every set `S` of `2d` vertices
without an antipodal pair the common link `⋂_{v ∈ S} lk(v)` (the clique complex of the common
neighbourhood of `S`) is nonempty and path-connected, and that `Z̃(G)` has at least `2d + 4`
vertices. Then `|Z̃(G)|` is `d`-connected. -/
theorem lemma_12 (d : ℕ) (hcard : 2 * d + 4 ≤ Fintype.card (Signed.Label V))
    (hCN : ∀ S : Finset (Signed.Label V), Adm antipodal S → S.card ≤ 2 * d + 1 →
      ∃ x, ∀ s ∈ S, (ztGraph G).Adj x s)
    (hCC : ∀ S : Finset (Signed.Label V), Adm antipodal S → S.card = 2 * d →
      IsConnBelow 1 (Nerve.Poly (cliqueCx (ztGraph G) ↑(commonNbhd (ztGraph G) univ S)))) :
    IsNConnected d (Ztilde G) := by
  rw [isNConnected_Ztilde_iff, ← Finset.coe_univ]
  refine isConnBelow_cliqueCx_of_commonNbhd antiRel_antipodal (fun _ _ h => not_adj_of_antipodal h)
    (fun _ _ _ h => not_adj_and_adj_of_antipodal h) d univ (fun S _ hSa hSc => ?_)
    (fun S _ hSa hSc => hCC S hSa hSc) (Or.inr (by rwa [Finset.card_univ]))
  obtain ⟨x, hx⟩ := hCN S hSa hSc
  exact ⟨x, mem_commonNbhd.2 ⟨Finset.mem_univ x, hx⟩⟩

/-- The form of `lemma_12` with connected common neighbourhood graphs, the form of the
hypothesis supplied by Lemma 16. -/
theorem isNConnected_Ztilde_of_connected (d : ℕ)
    (hcard : 2 * d + 4 ≤ Fintype.card (Signed.Label V))
    (hCN : ∀ S : Finset (Signed.Label V), Adm antipodal S → S.card ≤ 2 * d + 1 →
      ∃ x, ∀ s ∈ S, (ztGraph G).Adj x s)
    (hCC : ∀ S : Finset (Signed.Label V), Adm antipodal S → S.card = 2 * d →
      ((ztGraph G).induce ↑(commonNbhd (ztGraph G) univ S)).Connected) :
    IsNConnected d (Ztilde G) :=
  lemma_12 G d hcard hCN fun S hSa hSc => isConnBelow_one_cliqueCx_of_connected (hCC S hSa hSc)

omit [Fintype V] [DecidableEq V] in
/-- Two vertices of an admissible set with the same underlying vertex are equal. -/
theorem eq_of_base_eq {S : Finset (Signed.Label V)} (hS : Adm antipodal S) {a b : Signed.Label V}
    (ha : a ∈ S) (hb : b ∈ S) (h : Signed.base a = Signed.base b) : a = b := by
  rcases a with a | a <;> rcases b with b | b <;> simp only [Signed.base, Sum.elim_inl,
    Sum.elim_inr, id] at h <;> subst h
  · rfl
  · exact absurd rfl (hS _ ha _ hb)
  · exact absurd rfl (hS _ ha _ hb)
  · rfl

/-- An admissible set of at most `n ≤ |V|` signed vertices extends to an admissible set of exactly
`n` signed vertices. -/
theorem exists_adm_superset {S : Finset (Signed.Label V)} (hS : Adm antipodal S) {n : ℕ}
    (hSn : S.card ≤ n) (hn : n ≤ Fintype.card V) :
    ∃ T, S ⊆ T ∧ Adm antipodal T ∧ T.card = n := by
  set B := S.image Signed.base
  have hB : B.card = S.card :=
    Finset.card_image_of_injOn fun a ha b hb h => eq_of_base_eq hS ha hb h
  have hBc : n - S.card ≤ (univ \ B).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hB]
    omega
  obtain ⟨R, hR, hRc⟩ := Finset.exists_subset_card_eq hBc
  have hRB : ∀ r ∈ R, r ∉ B := fun r hr => (Finset.mem_sdiff.1 (hR hr)).2
  have hdisj : Disjoint S (R.map ⟨Sum.inl, Sum.inl_injective⟩) := by
    refine Finset.disjoint_left.2 fun a ha ha' => ?_
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 ha'
    exact hRB r hr (Finset.mem_image.2 ⟨_, ha, rfl⟩)
  refine ⟨S ∪ R.map ⟨Sum.inl, Sum.inl_injective⟩, Finset.subset_union_left, ?_, ?_⟩
  · intro a ha b hb hab
    rw [antipodal] at hab
    subst hab
    rw [Finset.mem_union, Finset.mem_map] at ha hb
    rcases ha with ha | ⟨r, hr, rfl⟩ <;> rcases hb with hb | ⟨r', hr', hb⟩
    · exact hS _ ha _ hb rfl
    · rcases a with a | a <;> simp [Signed.flip] at hb
      subst hb
      exact hRB _ hr' (Finset.mem_image.2 ⟨_, ha, rfl⟩)
    · exact hRB r hr (Finset.mem_image.2 ⟨_, hb, rfl⟩)
    · simp [Signed.flip] at hb
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]
    omega

/-- **Lemma 12** of arXiv:2210.11316 with the printed hypotheses: for `d ≥ 1` and `|V| ≥ 2d + 1`,
if every set of exactly `2d + 1` vertices of `Z̃(G)` without an antipodal pair has a common
neighbour and the common link of every set of `2d` vertices without an antipodal pair is
nonempty and path-connected, then `|Z̃(G)|` is `d`-connected. -/
theorem lemma_12_exact (d : ℕ) (hd : 1 ≤ d) (hV : 2 * d + 1 ≤ Fintype.card V)
    (hCN : ∀ S : Finset (Signed.Label V), Adm antipodal S → S.card = 2 * d + 1 →
      ∃ x, ∀ s ∈ S, (ztGraph G).Adj x s)
    (hCC : ∀ S : Finset (Signed.Label V), Adm antipodal S → S.card = 2 * d →
      IsConnBelow 1 (Nerve.Poly (cliqueCx (ztGraph G) ↑(commonNbhd (ztGraph G) univ S)))) :
    IsNConnected d (Ztilde G) := by
  refine lemma_12 G d ?_ (fun S hSa hSc => ?_) hCC
  · simp only [Fintype.card_sum]
    omega
  · obtain ⟨T, hST, hTa, hTc⟩ := exists_adm_superset hSa hSc hV
    obtain ⟨x, hx⟩ := hCN T hTa hTc
    exact ⟨x, fun s hs => hx s (hST hs)⟩

omit [Fintype V] in
/-- The graph of the deleted join of a simplex on `V`, the boundary of the cross-polytope: two
distinct signed vertices are joined unless they are antipodal. -/
def crossGraph (V : Type) : SimpleGraph (Signed.Label V) where
  Adj a b := a ≠ b ∧ ¬ antipodal a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 (antiRel_antipodal.symm _ _ h')⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype V] [DecidableEq V] in
/-- The clique complex of `crossGraph V` on `W` is the subcomplex of the deleted join of the simplex
on `V` induced on `W`: its faces are the nonempty subsets of `W` without an antipodal pair. -/
theorem mem_cliqueCx_crossGraph {W : Set (Signed.Label V)} {σ : Finset (Signed.Label V)} :
    σ ∈ cliqueCx (crossGraph V) W ↔ σ.Nonempty ∧ (σ : Set (Signed.Label V)) ⊆ W ∧
      Adm antipodal σ := by
  rw [mem_cliqueCx]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h a ha b hb hab => ?_,
    fun h a ha b hb hne => ⟨hne, h a ha b hb⟩⟩
  exact (h ha hb fun e => antiRel_antipodal.irrefl a (e ▸ hab)).2 hab

omit [Fintype V] in
/-- **Claim 14** of arXiv:2210.11316: an induced subcomplex of the deleted join of a simplex with
at least `2d + 4` vertices is `d`-connected. -/
theorem claim_14 (d : ℕ) (W : Finset (Signed.Label V)) (hW : 2 * d + 4 ≤ W.card) :
    IsConnBelow (d + 1) (Nerve.Poly (cliqueCx (crossGraph V) ↑W)) :=
  (isConnBelow_cliqueCx_of_adj_iff antiRel_antipodal (fun _ _ => Iff.rfl) W
    (Finset.card_pos.1 (by omega))).mono (by omega)

end RandomInvolution
