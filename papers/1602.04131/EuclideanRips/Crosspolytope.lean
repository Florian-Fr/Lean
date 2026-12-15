module

public import EuclideanRips.Defs
public import TopComb.Nerve.Models

/-!
# Rips complexes isomorphic to crosspolytopes, and links of normal pseudomanifolds

Section 6 of arXiv:1602.04131. Rips complexes at scale `1` are flag complexes: their faces are
the nonempty sets of pairwise adjacent points. A labelling `F : Fin j × Bool → E` exhibits the
Rips complex of its image as the boundary `O_{j-1}` of the `j`-dimensional crosspolytope
(`crossBoundary j`) exactly when two labels give points at distance less than `1` precisely when
they are equal or not antipodal (`IsCrossLabel`, `Rips_eq_map_iff`).

* `exists_crossBoundary_of_links`: a finite connected Rips complex at scale `1` in a metric space
  all of whose vertex links are isomorphic to `O_{d-1}` (`crossBoundary d`), `d ≥ 2`, is
  isomorphic to `O_d` (`crossBoundary (d + 1)`).
* `isNormalPseudomanifold_linkPts`: the vertex links of a Rips complex that is a `d`-dimensional
  normal pseudomanifold, `d ≥ 2`, are `(d − 1)`-dimensional normal pseudomanifolds. The link of
  `v` is `R(X_v)` (`link_Rips_singleton`), and the library's
  `TopComb.Pseudomanifold.IsNormalPseudomanifold.link_singleton` applies.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex TopComb
open TopComb.Pseudomanifold (IsConnectedComplex IsNormalPseudomanifold)

namespace EuclideanRips

/-! ### Antipodal pairs -/

theorem noAntipodal_iff {j : ℕ} {s : Finset (Fin j × Bool)} :
    Nerve.NoAntipodal s ↔ ∀ p ∈ s, ∀ q ∈ s, p.1 = q.1 → p = q := by
  constructor
  · rintro h ⟨i, b⟩ hp ⟨k, c⟩ hq (rfl : i = k)
    cases b <;> cases c
    · rfl
    · exact (h i ⟨hp, hq⟩).elim
    · exact (h i ⟨hq, hp⟩).elim
    · rfl
  · intro h i hi
    simpa using h _ hi.1 _ hi.2 rfl

/-! ### Labellings by the vertices of a crosspolytope -/

section Metric

variable {E : Type*} [MetricSpace E]

/-- A labelling of points by the vertices `Fin j × Bool` of `crossBoundary j` in which two
labels give points at distance less than `1` exactly when they are equal or not antipodal. -/
def IsCrossLabel {j : ℕ} (F : Fin j × Bool → E) : Prop :=
  ∀ p q, dist (F p) (F q) < 1 ↔ (p.1 = q.1 → p = q)

theorem IsCrossLabel.injective {j : ℕ} {F : Fin j × Bool → E} (hF : IsCrossLabel F) :
    Function.Injective F := by
  rintro ⟨i, b⟩ ⟨k, c⟩ h
  have h1 := hF (i, b) (i, !b)
  have h2 := hF (k, c) (i, !b)
  rw [h, h2] at h1
  cases b <;> cases c <;> simp_all

variable [DecidableEq E]

theorem pair_mem_Rips_one {X : Finset E} {a b : E} :
    ({a, b} : Finset E) ∈ Rips X 1 ↔ a ∈ X ∧ b ∈ X ∧ dist a b < 1 := by
  rw [mem_Rips_iff one_pos]
  simp only [Finset.insert_nonempty, true_and, Finset.insert_subset_iff,
    Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq, dist_self, zero_lt_one, dist_comm b a]
  tauto

theorem image_mem_Rips_iff {j : ℕ} {F : Fin j × Bool ↪ E} (hF : IsCrossLabel F)
    (σ : Finset (Fin j × Bool)) :
    σ.image F ∈ Rips (Finset.univ.map F) 1 ↔ σ ∈ Nerve.crossBoundary j := by
  rw [mem_Rips_iff one_pos, Nerve.mem_crossBoundary, noAntipodal_iff]
  have hsub : σ.image F ⊆ Finset.univ.map F := fun x hx => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_map_of_mem F (Finset.mem_univ p)
  simp only [Finset.image_nonempty, Finset.forall_mem_image, hsub, true_and]
  exact and_congr_right fun _ => ⟨fun h p hp q hq => (hF p q).1 (h hp hq),
    fun h p hp q hq => (hF p q).2 (h p hp q hq)⟩

/-- A bijection `F` from the vertices of `crossBoundary j` onto `X` is an isomorphism of
`crossBoundary j` onto the Rips complex of `X` at scale `1` exactly when it is a crosspolytope
labelling. -/
theorem Rips_eq_map_iff {j : ℕ} {X : Finset E} (F : Fin j × Bool ↪ E)
    (hX : Finset.univ.map F = X) :
    Rips X 1 = (Nerve.crossBoundary j).map F ↔ IsCrossLabel F := by
  subst hX
  constructor
  · intro h p q
    have hpq : ({F p, F q} : Finset E) = ({p, q} : Finset _).image F := by
      simp [Finset.image_insert]
    have := pair_mem_Rips_one (X := Finset.univ.map F) (a := F p) (b := F q)
    rw [h, hpq, image_mem_map_iff F.injective, Nerve.mem_crossBoundary, noAntipodal_iff] at this
    simp only [Finset.mem_map_of_mem F (Finset.mem_univ _), true_and] at this
    rw [← this]
    simp only [Finset.insert_nonempty, true_and, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq, imp_self, true_and, and_true]
    constructor
    · intro h; exact h.1
    · intro h
      refine ⟨h, fun hqp => ?_⟩
      exact (h hqp.symm).symm
  · intro hF
    apply SetLike.ext
    intro s
    rw [mem_map_iff]
    constructor
    · intro hs
      have he : (Finset.univ.filter fun p => F p ∈ s).image F = s := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨p, hp, rfl⟩; exact hp
        · intro hx
          obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 (hs.2.1 hx)
          exact ⟨p, hx, rfl⟩
      exact ⟨_, (image_mem_Rips_iff hF _).1 (by rw [he]; exact hs), he⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact (image_mem_Rips_iff hF σ).2 hσ

/-! ### The characterization of crosspolytopes by their links -/

theorem mem_linkPts_comm {X : Finset E} {v x : E} (hv : v ∈ X) (hx : x ∈ X) :
    x ∈ linkPts X v ↔ v ∈ linkPts X x := by
  simp only [mem_linkPts, hv, hx, true_and, dist_comm x v, ne_comm]

/-- In a crosspolytope labelling of the link of `u`, a vertex `v` of that link has one antipode
`w`, which is not adjacent to `v`, and every other vertex of the link of `u` is adjacent to both
`v` and `w`. -/
theorem exists_antipode {j : ℕ} {X : Finset E} {u v : E} {g : Fin j × Bool ↪ E}
    (hg : Finset.univ.map g = linkPts X u) (hgc : IsCrossLabel g)
    (hv : v ∈ linkPts X u) :
    ∃ w ∈ linkPts X u, w ∉ linkPts X v ∧ w ≠ v ∧ ∀ x ∈ linkPts X u,
      x ≠ v → x ≠ w → x ∈ linkPts X v ∧ dist x w < 1 := by
  rw [← hg] at hv ⊢
  obtain ⟨⟨i, b⟩, -, rfl⟩ := Finset.mem_map.1 hv
  have hX : ∀ q, g q ∈ X := fun q =>
    (mem_linkPts.1 (hg ▸ Finset.mem_map_of_mem g (Finset.mem_univ q))).2.1
  refine ⟨g (i, !b), Finset.mem_map_of_mem g (Finset.mem_univ _), ?_, ?_, ?_⟩
  · rw [mem_linkPts, hgc]
    cases b <;> simp
  · exact fun h => by cases b <;> simp at h
  · intro x hx hxv hxw
    obtain ⟨⟨k, c⟩, -, rfl⟩ := Finset.mem_map.1 hx
    have hk : k ≠ i := by
      rintro rfl
      cases b <;> cases c <;> simp_all
    exact ⟨mem_linkPts.2 ⟨hxv, hX _, (hgc _ _).2 fun h => (hk h).elim⟩,
      (hgc _ _).2 fun h => (hk h).elim⟩

/-- The characterization of crosspolytopes in Section 6 of arXiv:1602.04131, for a finite set in
a metric space: if the Rips complex at scale `1` is connected and the neighbors of every point
carry a crosspolytope labelling by `Fin d × Bool`, `d ≥ 2`, then `X` carries a crosspolytope
labelling by `Fin (d + 1) × Bool`. -/
theorem exists_isCrossLabel_of_links {d : ℕ} (hd : 2 ≤ d) (X : Finset E)
    (hX : IsConnectedComplex (Rips X 1))
    (hlk : ∀ v ∈ X, ∃ f : Fin d × Bool ↪ E, Finset.univ.map f = linkPts X v ∧
      IsCrossLabel f) :
    ∃ F : Fin (d + 1) × Bool ↪ E, Finset.univ.map F = X ∧ IsCrossLabel F := by
  obtain ⟨⟨v, hv⟩, hconn⟩ := hX
  rw [singleton_mem_Rips] at hv
  obtain ⟨f, hfN, hfc⟩ := hlk v hv
  set N := linkPts X v with hN
  have hfmem : ∀ p, f p ∈ N := fun p => hfN ▸ Finset.mem_map_of_mem f (Finset.mem_univ p)
  have hNX : ∀ {x}, x ∈ N → x ∈ X := fun hx => (mem_linkPts.1 hx).2.1
  -- `P u w`: `w` is the antipode of `v` in the link of `u`.
  let P : E → E → Prop := fun u w => w ∈ linkPts X u ∧ w ∉ N ∧ w ≠ v ∧
    ∀ x ∈ linkPts X u, x ≠ v → x ≠ w → x ∈ N ∧ dist x w < 1
  have hopp : ∀ u ∈ N, ∃ w, P u w := fun u hu => by
    obtain ⟨g, hgN, hgc⟩ := hlk u (hNX hu)
    obtain ⟨w, hw⟩ := exists_antipode hgN hgc ((mem_linkPts_comm hv (hNX hu)).1 hu)
    exact ⟨w, hw⟩
  have huniq : ∀ u w w', w ∈ linkPts X u → w ∉ N → w ≠ v → P u w' → w = w' := by
    intro u w w' hw hwN hwv hP
    by_contra hww
    exact hwN (hP.2.2.2 w hw hwv hww).1
  have hadj : ∀ u ∈ N, ∀ u' ∈ N, dist u u' < 1 → ∀ w w', P u w → P u' w' → w = w' := by
    intro u hu u' hu' huu w w' hP hP'
    by_cases h : u' = u
    · subst h
      exact huniq _ _ _ hP.1 hP.2.1 hP.2.2.1 hP'
    have hu'u : u' ∈ linkPts X u :=
      mem_linkPts.2 ⟨h, hNX hu', by rwa [dist_comm]⟩
    have hu'w : u' ≠ w := fun e => hP.2.1 (e ▸ hu')
    have hd' := (hP.2.2.2 u' hu'u (mem_linkPts.1 hu').1 hu'w).2
    exact huniq u' w w'
      (mem_linkPts.2 ⟨Ne.symm hu'w, (mem_linkPts.1 hP.1).2.1, by rwa [dist_comm]⟩)
      hP.2.1 hP.2.2.1 hP'
  have hall : ∀ p q, ∀ w w', P (f p) w → P (f q) w' → w = w' := by
    intro p q w w' hP hP'
    by_cases hpq : p.1 = q.1 → p = q
    · exact hadj _ (hfmem p) _ (hfmem q) ((hfc p q).2 hpq) w w' hP hP'
    obtain ⟨i, hi⟩ : ∃ i : Fin d, i ≠ p.1 := by
      by_cases h0 : p.1 = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, fun h => by simp [h0, Fin.ext_iff] at h⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
    have hq : q.1 = p.1 := (not_imp.1 hpq).1.symm
    obtain ⟨w'', hP''⟩ := hopp _ (hfmem (i, false))
    have h1 := hadj _ (hfmem p) _ (hfmem (i, false))
      ((hfc _ _).2 fun h => (hi h.symm).elim) w w'' hP hP''
    have h2 := hadj _ (hfmem q) _ (hfmem (i, false))
      ((hfc _ _).2 fun h => (hi (h.symm.trans hq)).elim) w' w'' hP' hP''
    rw [h1, h2]
  obtain ⟨w, hw⟩ := hopp _ (hfmem (⟨0, by omega⟩, false))
  have hPw : ∀ u ∈ N, P u w := by
    intro u hu
    obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 (hfN ▸ hu)
    obtain ⟨w', hw'⟩ := hopp _ hu
    rwa [hall _ _ _ _ hw hw']
  have hwX : w ∈ X := (mem_linkPts.1 hw.1).2.1
  have hwv : ¬ dist w v < 1 := fun h => hw.2.1 (mem_linkPts.2 ⟨hw.2.2.1, hwX, h⟩)
  have huw : ∀ u ∈ N, dist u w < 1 := fun u hu => by
    rw [dist_comm]; exact (mem_linkPts.1 (hPw u hu).1).2.2
  -- the neighbors of `w` are those of `v`
  have hNw : linkPts X w = N := by
    obtain ⟨g, hgN, -⟩ := hlk w hwX
    refine (Finset.eq_of_subset_of_card_le (fun u hu => ?_) ?_).symm
    · exact mem_linkPts.2 ⟨fun e => hw.2.1 (e ▸ hu), hNX hu, huw u hu⟩
    · rw [← hgN, ← hfN, Finset.card_map, Finset.card_map]
  -- `X = {v, w} ∪ N`
  have hcl : ∀ y ∈ X, y = v ∨ y = w ∨ y ∈ N := by
    intro y hy
    refine Relation.ReflTransGen.head_induction_on (hconn y v (singleton_mem_Rips.2 hy)
      (singleton_mem_Rips.2 hv)) (Or.inl rfl) ?_
    intro a c hac _ hc
    obtain ⟨haX, -, had⟩ := pair_mem_Rips_one.1 hac
    by_cases hca : a = c
    · exact hca ▸ hc
    have ha : a ∈ linkPts X c := mem_linkPts.2 ⟨hca, haX, had⟩
    rcases hc with rfl | rfl | hc
    · exact Or.inr (Or.inr ha)
    · exact Or.inr (Or.inr (hNw ▸ ha))
    · by_cases hav : a = v
      · exact Or.inl hav
      by_cases haw : a = w
      · exact Or.inr (Or.inl haw)
      exact Or.inr (Or.inr ((hPw c hc).2.2.2 a ha hav haw).1)
  -- the labelling
  let F : Fin (d + 1) × Bool → E := fun p =>
    Fin.lastCases (if p.2 then w else v) (fun i => f (i, p.2)) p.1
  have hFc : IsCrossLabel F := by
    rintro ⟨i, b⟩ ⟨k, c⟩
    induction i using Fin.lastCases with
    | last =>
      induction k using Fin.lastCases with
      | last =>
        simp only [F, Fin.lastCases_last, true_imp_iff, Prod.mk.injEq, true_and]
        cases b <;> cases c <;> simp [hwv, dist_comm v w]
      | cast k =>
        have := (Fin.castSucc_lt_last k).ne
        simp only [F, Fin.lastCases_last, Fin.lastCases_castSucc, this.symm, false_imp_iff,
          iff_true]
        have h1 := (mem_linkPts.1 (hfmem (k, c))).2.2
        cases b
        · simpa [dist_comm] using h1
        · simpa [dist_comm] using huw _ (hfmem (k, c))
    | cast i =>
      induction k using Fin.lastCases with
      | last =>
        have := (Fin.castSucc_lt_last i).ne
        simp only [F, Fin.lastCases_last, Fin.lastCases_castSucc, this, false_imp_iff,
          iff_true]
        have h1 := (mem_linkPts.1 (hfmem (i, b))).2.2
        cases c
        · simpa using h1
        · simpa using huw _ (hfmem (i, b))
      | cast k =>
        simp only [F, Fin.lastCases_castSucc, Fin.castSucc_inj, Prod.mk.injEq]
        rw [hfc]
        simp
  have hFX : ∀ p, F p = v ∨ F p = w ∨ F p ∈ N := by
    rintro ⟨i, b⟩
    induction i using Fin.lastCases
    · cases b <;> simp [F]
    · simp [F, hfmem]
  refine ⟨⟨F, hFc.injective⟩, ?_, hFc⟩
  ext y
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨p, rfl⟩
    rcases hFX p with h | h | h
    · exact h ▸ hv
    · exact h ▸ hwX
    · exact hNX h
  · intro hy
    rcases hcl y hy with rfl | rfl | hy
    · exact ⟨(Fin.last d, false), by simp [F]⟩
    · exact ⟨(Fin.last d, true), by simp [F]⟩
    · obtain ⟨⟨k, c⟩, -, rfl⟩ := Finset.mem_map.1 (hfN ▸ hy)
      exact ⟨(k.castSucc, c), by simp [F]⟩

/-- The characterization of crosspolytopes cited in the proof of Theorem 6.3 of arXiv:1602.04131
(Deza et al.), for Rips complexes in a metric space: a finite connected Rips complex at scale `1`
whose vertex links are all isomorphic to `O_{d-1}` (`crossBoundary d`), `d ≥ 2`, is isomorphic to
`O_d` (`crossBoundary (d + 1)`). -/
theorem exists_crossBoundary_of_links {d : ℕ} (hd : 2 ≤ d) (X : Finset E)
    (hX : IsConnectedComplex (Rips X 1))
    (hlk : ∀ v ∈ X, ∃ f : Fin d × Bool ↪ E, Finset.univ.map f = linkPts X v ∧
      Rips (linkPts X v) 1 = (Nerve.crossBoundary d).map f) :
    ∃ f : Fin (d + 1) × Bool ↪ E, Finset.univ.map f = X ∧
      Rips X 1 = (Nerve.crossBoundary (d + 1)).map f := by
  obtain ⟨F, hFX, hF⟩ := exists_isCrossLabel_of_links hd X hX fun v hv => by
    obtain ⟨f, hf, hfR⟩ := hlk v hv
    exact ⟨f, hf, (Rips_eq_map_iff f hf).1 hfR⟩
  exact ⟨F, hFX, (Rips_eq_map_iff F hFX).2 hF⟩

/-- In Section 6 of arXiv:1602.04131 the link of a vertex `v` of a Rips complex at scale `1` is
the Rips complex of `X_v`. -/
theorem link_Rips_singleton {X : Finset E} {v : E} (hv : v ∈ X) :
    link (Rips X 1) {v} = Rips (linkPts X v) 1 := by
  apply SetLike.ext
  intro ρ
  rw [mem_link_nonempty, Finset.union_comm, Finset.singleton_union, mem_Rips_iff one_pos,
    mem_Rips_iff one_pos, Finset.disjoint_singleton_right]
  simp only [Finset.mem_insert, forall_eq_or_imp, dist_self, zero_lt_one, true_and,
    Finset.subset_iff, mem_linkPts, hv]
  constructor
  · rintro ⟨hne, hvρ, -, hρX, -, hρρ⟩
    exact ⟨hne, fun x hx => ⟨fun e => hvρ (e ▸ hx), hρX x hx, (hρρ x hx).1⟩,
      fun x hx => (hρρ x hx).2⟩
  · rintro ⟨hne, hρ, hρρ⟩
    exact ⟨hne, fun h => (hρ h).1 rfl, Finset.insert_nonempty v ρ, fun x hx => (hρ hx).2.1,
      fun x hx => by rw [dist_comm]; exact (hρ hx).2.2, fun x hx => ⟨(hρ hx).2.2, hρρ x hx⟩⟩

/-- Section 6 of arXiv:1602.04131: the vertex links of a Rips complex at scale `1` that is a
`d`-dimensional normal pseudomanifold, `d ≥ 2`, are `(d − 1)`-dimensional normal
pseudomanifolds; the link of `v` is `R(X_v)` (`link_Rips_singleton`). -/
theorem isNormalPseudomanifold_linkPts {d : ℕ} (hd : 2 ≤ d) {X : Finset E}
    (hX : IsNormalPseudomanifold (Rips X 1) d) {v : E} (hv : v ∈ X) :
    IsNormalPseudomanifold (Rips (linkPts X v) 1) (d - 1) := by
  rw [← link_Rips_singleton hv]
  exact hX.link_singleton hd (singleton_mem_Rips.2 hv)

end Metric

end EuclideanRips
