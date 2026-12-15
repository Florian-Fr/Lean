module

public import TopComb.Simplicial.Homology.Join
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section

/-!
# Vanishing of the homology of flag complexes in high degrees

Chains are the set-indexed chains of `TopComb.SetChain` on a finite linearly ordered vertex type
`β`, and `G` is a graph on `β`.

* `acyc_of_cone`: a family of faces closed under adding a vertex `v` (a cone with apex `v`) has no
  reduced homology;
* `acyc_of_link`: the Mayer–Vietoris step for the star of a vertex: `S` is acyclic in a degree if
  the faces of `S` without `v` are, and the link of `v` is in the degree below;
* `cliqueFaces G W`: the faces (with `∅`) of the induced subcomplex `X[W]` of the clique complex
  `X` of `G`;
* `hZero_cliqueFaces_of_card_le`: a flag complex on at most `2j + 1` vertices has `H̃_j = 0`;
* `Degenerate G U k`: every nonempty subset of `U` has a vertex with at most `k` neighbours in it;
  `hZero_cliqueFaces_of_degenerate`: if `U` is `(2d + 1)`-degenerate, then `H̃_q(X[U]) = 0` for
  `q ≥ d + 1`;
* `StrongAdj G d`: two cliques with at least `d + 2` vertices sharing at least `d + 1`;
  `hZero_cliqueFaces_of_strongClass`: if the vertices of the cliques in each class of the
  equivalence relation it generates lie in a `(2d + 1)`-degenerate set, then
  `H̃_q(X[W]) = 0` for every `W` and every `q ≥ d + 1`;
* `sepFaces G U₁ U₂`: for disjoint `U₁`, `U₂`, the faces `A ∪ B` with `A` a clique in `U₁`, `B` a
  clique in `U₂` and no edge between `A` and `B`; `hZero_sepFaces`: if every `X[W]` has
  `H̃_q = 0` for `q ≥ d + 1` and the cliques in `U₁` have at most `c` vertices, then this complex
  has `H̃_j = 0` for `j ≥ c + d + 1`.

The last three give a homological form of G. Malen's theorem on the collapsibility of random clique
complexes (arXiv:1903.05055, Theorem 3.1 together with Lemma 3.6), in which every face of dimension
at least `d + 1` is assigned to the class of its `(d + 2)`-subsets, and the vanishing of the
homology of the complexes `Z̃(G)` and `Z(G)` of arXiv:2210.11316 in high degrees.
-/

noncomputable section

open Finset Finsupp

namespace TopComb.SetChain

variable {β : Type*} [LinearOrder β] [Fintype β] (R : Type*) [CommRing R]

/-! ### Cones and the star of a vertex -/

/-- **Cones are acyclic.** If `S` is closed under adding the vertex `v`, every cycle of `S`
bounds in `S`. -/
theorem acyc_of_cone {S : Set (Finset β)} {v : β} (hv : ∀ s ∈ S, insert v s ∈ S) (n : ℕ) :
    Acyc R S n := by
  classical
  intro z hz hbz
  -- the cone `v * z` on the faces of `z` without `v`
  let y : Finset β →₀ R := Finsupp.equivFunOnFinite.symm fun t =>
    if v ∈ t then sgn R t v * z (t.erase v) else 0
  have hy : ∀ t, y t = if v ∈ t then sgn R t v * z (t.erase v) else 0 := fun t => rfl
  have hunit : ∀ (s : Finset β) (w : β), IsUnit (sgn R s w) := fun s w =>
    (isUnit_neg_one (α := R)).pow _
  -- `∂y` agrees with `z` on the faces without `v`
  have h1 : ∀ s, v ∉ s → bd R y s = z s := by
    intro s hs
    rw [bd_apply, Finset.sum_eq_single v]
    · rw [hy, ite_eq_left (mem_insert_self v s), erase_insert hs, ← mul_assoc, sgn_sq, one_mul]
    · intro w _ hwv
      rw [hy, ite_eq_right (by simp [Ne.symm hwv, hs]), mul_zero]
    · intro h; exact absurd (by simpa using hs) h
  set c := z - bd R y with hcdef
  have hbc : bd R c = 0 := by rw [hcdef, map_sub, hbz, bd_bd, sub_zero]
  have hc1 : ∀ s, v ∉ s → c s = 0 := fun s hs => by
    rw [hcdef, Finsupp.sub_apply, h1 s hs, sub_self]
  have hc0 : c = 0 := by
    ext t
    rw [Finsupp.coe_zero, Pi.zero_apply]
    by_cases ht : v ∈ t
    · have h := congrArg (fun f => f (t.erase v)) hbc
      simp only [Finsupp.coe_zero, Pi.zero_apply] at h
      rw [bd_apply, Finset.sum_eq_single v] at h
      · rw [insert_erase ht] at h
        exact (hunit t v).mul_right_eq_zero.1 h
      · intro w _ hwv
        rw [hc1 _ (by simp [Ne.symm hwv]), mul_zero]
      · intro h; exact absurd (by simp) h
    · exact hc1 t ht
  refine ⟨y, ?_, ?_⟩
  · rw [supp_iff]
    intro t ht
    rw [hy] at ht
    split_ifs at ht with hvt
    · obtain ⟨h2, h3⟩ := (supp_iff R).1 hz _ (right_ne_zero_of_mul ht)
      refine ⟨by simpa [insert_erase hvt] using hv _ h2, ?_⟩
      rw [← insert_erase hvt, card_insert_of_notMem (notMem_erase v t), h3]
    · exact absurd rfl ht
  · have := sub_eq_zero.1 hc0
    exact this.symm

/-- **The star of a vertex** (a Mayer–Vietoris step). Let `S` be closed under subsets. If the
faces of `S` without `v` have no reduced homology in degree `j` and the link
`{s | v ∉ s, s ∪ {v} ∈ S}` has none in degree `j - 1`, then `S` has none in degree `j`. -/
theorem acyc_of_link {S : Set (Finset β)} (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (v : β) {j : ℕ}
    (hdel : Acyc R {s | s ∈ S ∧ v ∉ s} (j + 1))
    (hlk : Acyc R {s | v ∉ s ∧ insert v s ∈ S} j) : Acyc R S (j + 1) := by
  classical
  have hcone : ∀ s ∈ {s : Finset β | insert v s ∈ S},
      insert v s ∈ {s : Finset β | insert v s ∈ S} :=
    fun s hs => by simpa using hs
  have h := acyc_union R (S₁ := {s | s ∈ S ∧ v ∉ s}) (S₂ := {s | insert v s ∈ S})
    (fun s hs t ht => ⟨hS s hs.1 t ht, fun hv => hs.2 (ht hv)⟩)
    (fun s hs t ht => hS _ hs _ (insert_subset_insert v ht)) hdel (acyc_of_cone R hcone _)
    (by
      have : {s | s ∈ S ∧ v ∉ s} ∩ {s | insert v s ∈ S} = {s | v ∉ s ∧ insert v s ∈ S} := by
        ext s
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hS _ h.2 _ (subset_insert v s), h.1⟩, h.2⟩⟩
      rw [this]; exact hlk)
  have hU : {s | s ∈ S ∧ v ∉ s} ∪ {s | insert v s ∈ S} = S := by
    ext s
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact hS _ h _ (subset_insert v s)
    · intro h
      by_cases hv : v ∈ s
      · exact Or.inr (by rwa [insert_eq_of_mem hv])
      · exact Or.inl ⟨h, hv⟩
  rwa [hU] at h

omit [Fintype β] in
/-- A family of faces in which every face has fewer than `j` vertices is acyclic in degree
`j - 1`. -/
theorem acyc_of_card_lt {S : Set (Finset β)} {j : ℕ} (h : ∀ s ∈ S, #s < j) : Acyc R S j := by
  intro z hz _
  refine ⟨0, supp_zero R _ _, ?_⟩
  ext s
  rw [map_zero, Finsupp.coe_zero, Pi.zero_apply, eq_comm]
  by_contra hs
  obtain ⟨h1, h2⟩ := (supp_iff R).1 hz s hs
  exact absurd (h s h1) (by omega)

/-! ### Induced subcomplexes of a clique complex -/

/-- The faces of the induced subcomplex `X[W]` of the clique complex `X` of `G`, with `∅`. -/
def cliqueFaces (G : SimpleGraph β) (W : Finset β) : Set (Finset β) :=
  {σ | σ ⊆ W ∧ G.IsClique (σ : Set β)}

omit [LinearOrder β] [Fintype β] in
theorem cliqueFaces_down (G : SimpleGraph β) (W : Finset β) :
    ∀ s ∈ cliqueFaces G W, ∀ t ⊆ s, t ∈ cliqueFaces G W :=
  fun _ hs _ ht => ⟨ht.trans hs.1, hs.2.subset (by exact_mod_cast ht)⟩

omit [LinearOrder β] [Fintype β] in
theorem cliqueFaces_mono (G : SimpleGraph β) {W W' : Finset β} (h : W ⊆ W') :
    cliqueFaces G W ⊆ cliqueFaces G W' := fun _ hs => ⟨hs.1.trans h, hs.2⟩

omit [Fintype β] in
/-- The empty complex `X[∅] = {∅}` has no reduced homology in degrees `≥ 0`. -/
theorem hZero_cliqueFaces_empty (G : SimpleGraph β) (j : ℕ) : HZero R (cliqueFaces G ∅) j :=
  acyc_of_card_lt R fun s hs => by rw [subset_empty.1 hs.1]; simp

/-- The step of the vertex induction: `X[W] = X[W ∖ v] ∪ st(v)`, with `X[W ∖ v] ∩ st(v)` the
induced subcomplex on the neighbours of `v` in `W`. -/
theorem hZero_cliqueFaces_step (G : SimpleGraph β) {W : Finset β} {v : β} (hv : v ∈ W) {j : ℕ}
    (hdel : HZero R (cliqueFaces G (W.erase v)) j)
    (hlk : ∀ N ⊆ W, (∀ w ∈ N, G.Adj v w) → (∀ w ∈ W, G.Adj v w → w ∈ N) →
      Acyc R (cliqueFaces G N) j) :
    HZero R (cliqueFaces G W) j := by
  classical
  refine acyc_of_link R (cliqueFaces_down G W) v ?_ ?_
  · have : {s | s ∈ cliqueFaces G W ∧ v ∉ s} = cliqueFaces G (W.erase v) := by
      ext s
      simp only [cliqueFaces, Set.mem_ofPred_eq, subset_erase]
      tauto
    rw [this]; exact hdel
  · have : {s | v ∉ s ∧ insert v s ∈ cliqueFaces G W} = cliqueFaces G (W.filter (G.Adj v)) := by
      ext s
      simp only [cliqueFaces, Set.mem_ofPred_eq, insert_subset_iff, coe_insert,
        SimpleGraph.isClique_insert]
      constructor
      · rintro ⟨hvs, ⟨-, hsW⟩, hc, hadj⟩
        refine ⟨fun w hw => mem_filter.2 ⟨hsW hw, hadj w hw ?_⟩, hc⟩
        rintro rfl; exact hvs hw
      · rintro ⟨hs, hc⟩
        have hadj : ∀ w ∈ s, G.Adj v w := fun w hw => (mem_filter.1 (hs hw)).2
        refine ⟨fun hvs => (hadj v hvs).ne rfl, ⟨hv, fun w hw => (mem_filter.1 (hs hw)).1⟩, hc,
          fun w hw _ => hadj w hw⟩
    rw [this]
    exact hlk _ (filter_subset _ _) (fun w hw => (mem_filter.1 hw).2)
      (fun w hw h => mem_filter.2 ⟨hw, h⟩)

/-- **Flag complexes on few vertices.** A flag complex on at most `2j + 1` vertices has
`H̃_j = 0`. -/
theorem hZero_cliqueFaces_of_card_le (G : SimpleGraph β) :
    ∀ (j : ℕ) (W : Finset β), #W ≤ 2 * j + 1 → HZero R (cliqueFaces G W) j := by
  intro j
  induction j with
  | zero =>
    intro W hW
    rcases W.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact hZero_cliqueFaces_empty R G 0
    · refine acyc_of_cone R (S := cliqueFaces G W) (v := v)
        (fun s hs => ⟨insert_subset hv hs.1, ?_⟩) _
      intro a ha b hb hab
      exact absurd (card_le_one.1 (by omega) a (insert_subset hv hs.1 (mem_coe.1 ha)) b
        (insert_subset hv hs.1 (mem_coe.1 hb))) hab
  | succ j ih =>
    intro W
    induction hn : #W using Nat.strong_induction_on generalizing W with
    | _ n ihn =>
    intro hW
    by_cases hc : G.IsClique (W : Set β)
    · rcases W.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · exact hZero_cliqueFaces_empty R G _
      · exact acyc_of_cone R (S := cliqueFaces G W) (v := v)
          (fun s hs => ⟨insert_subset hv hs.1, hc.subset (coe_subset.2 (insert_subset hv hs.1))⟩)
          _
    · obtain ⟨v, hv, w, hw, hvw, hnadj⟩ : ∃ v ∈ W, ∃ w ∈ W, v ≠ w ∧ ¬ G.Adj v w := by
        by_contra h
        push Not at h
        exact hc fun a ha b hb hab => h a ha b hb hab
      refine hZero_cliqueFaces_step R G hv
        (ihn _ (by rw [← hn]; exact card_erase_lt_of_mem hv) _ rfl
          (by rw [card_erase_of_mem hv]; omega)) ?_
      intro N hNW hNadj _
      refine ih N ?_
      have hsub : N ⊆ (W.erase v).erase w := by
        intro x hx
        refine mem_erase.2 ⟨?_, mem_erase.2 ⟨?_, hNW hx⟩⟩
        · rintro rfl; exact hnadj (hNadj _ hx)
        · rintro rfl; exact (hNadj _ hx).ne rfl
      have := card_le_card hsub
      rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hvw, hw⟩), card_erase_of_mem hv] at this
      omega

/-! ### Degenerate vertex sets -/

/-- `U` is `k`-degenerate in `G`: every nonempty subset `T` of `U` has a vertex with at most `k`
neighbours in `T`. -/
def Degenerate (G : SimpleGraph β) (U : Finset β) (k : ℕ) : Prop :=
  ∀ T ⊆ U, T.Nonempty → ∃ v ∈ T, ∀ N ⊆ T, (∀ w ∈ N, G.Adj v w) → #N ≤ k

omit [LinearOrder β] [Fintype β] in
theorem Degenerate.mono {G : SimpleGraph β} {U U' : Finset β} {k : ℕ} (h : Degenerate G U k)
    (hU : U' ⊆ U) : Degenerate G U' k := fun T hT hne => h T (hT.trans hU) hne

/-- **Degenerate vertex sets.** If `U` is `(2d + 1)`-degenerate, then `H̃_q(X[U]) = 0` for all
`q ≥ d + 1`: remove a vertex with at most `2d + 1` neighbours; its link has `H̃_{q-1} = 0` by
`hZero_cliqueFaces_of_card_le`. -/
theorem hZero_cliqueFaces_of_degenerate (G : SimpleGraph β) {d : ℕ} :
    ∀ U : Finset β, Degenerate G U (2 * d + 1) → ∀ q, d + 1 ≤ q →
      HZero R (cliqueFaces G U) q := by
  intro U
  induction hn : #U using Nat.strong_induction_on generalizing U with
  | _ n ihn =>
  intro hU q hq
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact hZero_cliqueFaces_empty R G q
  obtain ⟨v, hv, hdeg⟩ := hU U subset_rfl hne
  refine hZero_cliqueFaces_step R G hv
    (ihn _ (by rw [← hn]; exact card_erase_lt_of_mem hv) _ rfl (hU.mono (erase_subset v U)) q hq)
    ?_
  intro N hNU hNadj _
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  exact hZero_cliqueFaces_of_card_le R G q' N (by have := hdeg N hNU hNadj; omega)

/-! ### Strong classes of cliques -/

/-- Two cliques with at least `d + 2` vertices that share at least `d + 1` vertices. -/
def StrongAdj (G : SimpleGraph β) (d : ℕ) (σ τ : Finset β) : Prop :=
  G.IsClique (σ : Set β) ∧ G.IsClique (τ : Set β) ∧ d + 2 ≤ #σ ∧ d + 2 ≤ #τ ∧ d + 1 ≤ #(σ ∩ τ)

/-- **Strong classes of cliques.** Suppose that for every clique `σ₀` with at least `d + 2`
vertices the cliques reachable from `σ₀` by `StrongAdj G d` lie in a `(2d + 1)`-degenerate vertex
set. Then
`H̃_q(X[W]) = 0` for every vertex set `W` and every `q ≥ d + 1`. A cycle splits into the parts
supported on the classes, each of which is a cycle (two faces of the cycle meeting in a face of
codimension one are in the same class) and bounds by `hZero_cliqueFaces_of_degenerate`. -/
theorem hZero_cliqueFaces_of_strongClass {G : SimpleGraph β} {d : ℕ}
    (h : ∀ σ₀ : Finset β, G.IsClique (σ₀ : Set β) → d + 2 ≤ #σ₀ → ∃ U : Finset β,
      (∀ σ, Relation.ReflTransGen (StrongAdj G d) σ₀ σ → σ ⊆ U) ∧ Degenerate G U (2 * d + 1))
    (W : Finset β) {q : ℕ} (hq : d + 1 ≤ q) : HZero R (cliqueFaces G W) q := by
  classical
  intro z hz hbz
  induction hn : #z.support using Nat.strong_induction_on generalizing z with
  | _ n ihn =>
  by_cases hz0 : z = 0
  · exact ⟨0, supp_zero R _ _, by rw [hz0, map_zero]⟩
  obtain ⟨σ₀, hσ₀⟩ := Finsupp.support_nonempty_iff.2 hz0
  obtain ⟨hσW, hσc⟩ := (supp_iff R).1 hz σ₀ (Finsupp.mem_support_iff.1 hσ₀)
  obtain ⟨U, hU, hdeg⟩ := h σ₀ hσW.2 (by omega)
  set C : Finset β → Prop := Relation.ReflTransGen (StrongAdj G d) σ₀ with hCdef
  set z₁ := z.filter C with hz₁
  set z₂ := z.filter fun s => ¬ C s with hz₂
  have hsum : z₁ + z₂ = z := Finsupp.filter_add_filter_not _ _
  -- faces of `z` through a common face of codimension one are in the same class
  have hbz₁ : bd R z₁ = 0 := by
    ext τ
    rw [Finsupp.coe_zero, Pi.zero_apply, bd_apply]
    by_cases hex : ∃ w ∈ univ \ τ, z (insert w τ) ≠ 0 ∧ C (insert w τ)
    · obtain ⟨w₀, hw₀, hz₀, hC₀⟩ := hex
      have h0 := congrArg (fun f => f τ) hbz
      simp only [Finsupp.coe_zero, Pi.zero_apply] at h0
      rw [bd_apply] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [hz₁, Finsupp.filter_apply]
      split_ifs with hCw
      · rfl
      · by_cases hzw : z (insert w τ) = 0
        · rw [hzw]
        · exfalso
          apply hCw
          obtain ⟨h1, h2⟩ := (supp_iff R).1 hz _ hzw
          obtain ⟨h1', h2'⟩ := (supp_iff R).1 hz _ hz₀
          have hτ : #τ = q := by
            rw [card_insert_of_notMem (by simpa using hw)] at h2; omega
          refine Relation.ReflTransGen.tail hC₀ ⟨h1'.2, h1.2, by omega, by omega, ?_⟩
          calc d + 1 ≤ #τ := by omega
            _ ≤ _ := card_le_card (subset_inter (subset_insert _ _) (subset_insert _ _))
    · push Not at hex
      refine Finset.sum_eq_zero fun w hw => ?_
      rw [hz₁, Finsupp.filter_apply]
      split_ifs with hCw
      · by_cases hzw : z (insert w τ) = 0
        · rw [hzw, mul_zero]
        · exact absurd hCw (hex w hw hzw)
      · rw [mul_zero]
  -- the part on the class of `σ₀` bounds in a degenerate induced subcomplex
  obtain ⟨y₁, hy₁, hby₁⟩ := hZero_cliqueFaces_of_degenerate R G (W ∩ U)
    (hdeg.mono inter_subset_right)
    q hq z₁ (by
      rw [supp_iff]
      intro s hs
      rw [hz₁, Finsupp.filter_apply] at hs
      split_ifs at hs with hCs
      · obtain ⟨h1, h2⟩ := (supp_iff R).1 hz s hs
        exact ⟨⟨subset_inter h1.1 (hU s hCs), h1.2⟩, h2⟩
      · exact absurd rfl hs) hbz₁
  -- the rest has a smaller support
  obtain ⟨y₂, hy₂, hby₂⟩ := ihn #z₂.support (by
      rw [← hn, hz₂, Finsupp.support_filter]
      exact card_lt_card (filter_ssubset.2 ⟨σ₀, hσ₀, fun h => h Relation.ReflTransGen.refl⟩))
    z₂ (by
      rw [supp_iff]
      intro s hs
      rw [hz₂, Finsupp.filter_apply] at hs
      split_ifs at hs <;> first | exact absurd rfl hs | exact (supp_iff R).1 hz s hs)
    (by rw [← hsum, map_add, hbz₁, zero_add] at hbz; exact hbz) rfl
  refine ⟨y₁ + y₂, supp_add R (supp_mono R (cliqueFaces_mono G inter_subset_left) hy₁) hy₂, ?_⟩
  rw [map_add, hby₁, hby₂, hsum]

/-! ### Separated joins of two induced subcomplexes -/

/-- The faces `A ∪ B` with `A ⊆ U₁`, `B ⊆ U₂` cliques of `G` and no edge between `A` and `B`, for
disjoint `U₁`, `U₂`: two distinct vertices of a face are adjacent iff they lie on the same side. -/
def sepFaces (G : SimpleGraph β) (U₁ U₂ : Finset β) : Set (Finset β) :=
  {τ | (∀ x ∈ τ, x ∈ U₁ ∨ x ∈ U₂) ∧ ∀ x ∈ τ, ∀ y ∈ τ, x ≠ y → (G.Adj x y ↔ (x ∈ U₁ ↔ y ∈ U₁))}

omit [LinearOrder β] [Fintype β] in
theorem sepFaces_down (G : SimpleGraph β) (U₁ U₂ : Finset β) :
    ∀ s ∈ sepFaces G U₁ U₂, ∀ t ⊆ s, t ∈ sepFaces G U₁ U₂ :=
  fun _ hs _ ht => ⟨fun x hx => hs.1 x (ht hx), fun x hx y hy => hs.2 x (ht hx) y (ht hy)⟩

/-- **Separated joins.** If every induced subcomplex `X[W]` has `H̃_q = 0` for `q ≥ d + 1`, and
the cliques of `G` inside `U₁` have at most `c` vertices, then the separated join `sepFaces G U₁ U₂`
of `X[U₁]` and `X[U₂]` (for disjoint `U₁`, `U₂`) has `H̃_j = 0` for all `j ≥ c + d + 1`. By
induction on `U₁`: the link of a vertex `a ∈ U₁` is the separated join of `X[U₁ ∩ N(a)]` and
`X[U₂ ∖ N(a)]`. -/
theorem hZero_sepFaces (G : SimpleGraph β) {d : ℕ}
    (hX : ∀ W : Finset β, ∀ q, d + 1 ≤ q → HZero R (cliqueFaces G W) q) :
    ∀ (c : ℕ) (U₁ U₂ : Finset β), Disjoint U₁ U₂ →
      (∀ σ ⊆ U₁, G.IsClique (σ : Set β) → #σ ≤ c) → ∀ j, c + d + 1 ≤ j →
        HZero R (sepFaces G U₁ U₂) j := by
  classical
  intro c U₁
  induction hn : #U₁ using Nat.strong_induction_on generalizing c U₁ with
  | _ n ihn =>
  intro U₂ hdisj hc j hj
  rcases U₁.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · have : sepFaces G ∅ U₂ = cliqueFaces G U₂ := by
      ext τ
      simp only [sepFaces, cliqueFaces, Set.mem_ofPred_eq, notMem_empty, false_or, iff_true]
      exact ⟨fun h => ⟨h.1, fun x hx y hy hxy => h.2 x hx y hy hxy⟩,
        fun h => ⟨h.1, fun x hx y hy hxy => h.2 hx hy hxy⟩⟩
    rw [this]; exact hX U₂ j (by omega)
  have haU₂ : a ∉ U₂ := disjoint_left.1 hdisj ha
  have hc1 : 1 ≤ c := by
    have := hc {a} (by simpa using ha) (by simp); simpa using this
  refine acyc_of_link R (sepFaces_down G U₁ U₂) a ?_ ?_
  · have : {s | s ∈ sepFaces G U₁ U₂ ∧ a ∉ s} = sepFaces G (U₁.erase a) U₂ := by
      ext τ
      simp only [sepFaces, Set.mem_ofPred_eq, mem_erase]
      constructor
      · rintro ⟨⟨h1, h2⟩, haτ⟩
        refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
        · have hxa : x ≠ a := fun h => haτ (h ▸ hx)
          rcases h1 x hx with h | h
          · exact Or.inl ⟨hxa, h⟩
          · exact Or.inr h
        · have hxa : x ≠ a := fun h => haτ (h ▸ hx)
          have hya : y ≠ a := fun h => haτ (h ▸ hy)
          simp only [hxa, hya, ne_eq, not_false_eq_true, true_and]
          exact h2 x hx y hy hxy
      · rintro ⟨h1, h2⟩
        have haτ : a ∉ τ := fun h => by
          rcases h1 a h with h' | h'
          · exact h'.1 rfl
          · exact haU₂ h'
        refine ⟨⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩, haτ⟩
        · rcases h1 x hx with h | h
          · exact Or.inl h.2
          · exact Or.inr h
        · have hxa : x ≠ a := fun h => haτ (h ▸ hx)
          have hya : y ≠ a := fun h => haτ (h ▸ hy)
          have := h2 x hx y hy hxy
          simp only [hxa, hya, ne_eq, not_false_eq_true, true_and] at this
          exact this
    rw [this]
    exact ihn _ (by rw [← hn]; exact card_erase_lt_of_mem ha) c _ rfl U₂
      (disjoint_of_subset_left (erase_subset a U₁) hdisj)
      (fun σ hσ hσc => hc σ (hσ.trans (erase_subset a U₁)) hσc) j hj
  · have hlk : {s | a ∉ s ∧ insert a s ∈ sepFaces G U₁ U₂} =
        sepFaces G (U₁.filter (G.Adj a)) (U₂.filter fun x => ¬ G.Adj a x) := by
      ext τ
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨haτ, hins⟩
        have hside : ∀ x ∈ τ, (G.Adj a x ↔ x ∈ U₁) := fun x hx => by
          have := hins.2 a (mem_insert_self _ _) x (mem_insert_of_mem hx)
            (fun h => haτ (h ▸ hx))
          simpa [ha] using this
        have hm : ∀ x ∈ τ, (x ∈ U₁.filter (G.Adj a) ↔ x ∈ U₁) := fun x hx => by
          rw [mem_filter]; exact ⟨fun h => h.1, fun h => ⟨h, (hside x hx).2 h⟩⟩
        refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
        · rcases hins.1 x (mem_insert_of_mem hx) with h | h
          · exact Or.inl (mem_filter.2 ⟨h, (hside x hx).2 h⟩)
          · exact Or.inr (mem_filter.2 ⟨h, fun h' => disjoint_left.1 hdisj ((hside x hx).1 h') h⟩)
        · rw [hm x hx, hm y hy]
          exact hins.2 x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy
      · intro h
        have hside : ∀ x ∈ τ, (G.Adj a x ↔ x ∈ U₁) := fun x hx => by
          rcases h.1 x hx with h' | h'
          · exact ⟨fun _ => (mem_filter.1 h').1, fun _ => (mem_filter.1 h').2⟩
          · exact ⟨fun h'' => absurd h'' (mem_filter.1 h').2,
              fun h'' => absurd (mem_filter.1 h').1 (disjoint_left.1 hdisj h'')⟩
        have hm : ∀ x ∈ τ, (x ∈ U₁.filter (G.Adj a) ↔ x ∈ U₁) := fun x hx => by
          rw [mem_filter]; exact ⟨fun h => h.1, fun h => ⟨h, (hside x hx).2 h⟩⟩
        have haτ : a ∉ τ := fun hx => by
          rcases h.1 a hx with h' | h'
          · exact G.irrefl (mem_filter.1 h').2
          · exact haU₂ (mem_filter.1 h').1
        refine ⟨haτ, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
        · rcases mem_insert.1 hx with rfl | hx
          · exact Or.inl ha
          · rcases h.1 x hx with h' | h'
            · exact Or.inl (mem_filter.1 h').1
            · exact Or.inr (mem_filter.1 h').1
        · rcases mem_insert.1 hx with hxa | hx' <;> rcases mem_insert.1 hy with hya | hy'
          · exact absurd (hxa.trans hya.symm) hxy
          · rw [hxa, hside y hy']; exact ⟨fun h => iff_of_true ha h, fun h => h.1 ha⟩
          · rw [hya, G.adj_comm, hside x hx']; exact ⟨fun h => iff_of_true h ha, fun h => h.2 ha⟩
          · rw [← hm x hx', ← hm y hy']; exact h.2 x hx' y hy' hxy
    rw [hlk]
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    refine ihn _ ?_ (c - 1) _ rfl _ ?_ ?_ j' (by omega)
    · rw [← hn]
      refine card_lt_card ⟨filter_subset _ _, fun h => ?_⟩
      exact G.irrefl (mem_filter.1 (h ha)).2
    · exact disjoint_of_subset_left (filter_subset _ _)
        (disjoint_of_subset_right (filter_subset _ _) hdisj)
    · intro σ hσ hσc
      have haσ : a ∉ σ := fun h => G.irrefl (mem_filter.1 (hσ h)).2
      have := hc (insert a σ) (insert_subset ha fun x hx => (mem_filter.1 (hσ hx)).1)
        (by
          rw [coe_insert, SimpleGraph.isClique_insert]
          exact ⟨hσc, fun b hb _ => (mem_filter.1 (hσ hb)).2⟩)
      rw [card_insert_of_notMem haσ] at this
      omega

end TopComb.SetChain
