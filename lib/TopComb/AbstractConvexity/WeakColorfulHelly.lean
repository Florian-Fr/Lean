module

public import TopComb.AbstractConvexity.Halfspace
public import TopComb.AbstractConvexity.Helly
public import TopComb.Piercing.WeakColorfulHelly
import TopComb.Combinatorics.DenseBoxes

/-!
# A weak colorful Helly theorem for separable convexity spaces

Let `C` be a separable convexity space with Radon number at most `r` whose halfspaces have dual VC
dimension at most `d`. For every `m` there is a number `p`, depending only on `r`, `d` and `m`, with
the following property. Let `F₀, …, F_d` be families of `p` convex sets such that every choice of
one member from each family has a common point. Then one of the families contains `m` members with a
common point. For convex lattice sets this is a theorem of I. Bárány and J. Matoušek.

The proof uses only a separating family `𝓗` of convex sets with dual VC dimension at most `d`, see
`TopComb.AbstractConvexity.IsSeparatingFamily`, and a bound for the Helly number.

* `TopComb.AbstractConvexity.exists_separated_of_iInter_hull_eq_empty`: if finitely many functions
  `f i : E → X` satisfy `⋂ i, hull (f i (E)) = ∅` and the Helly number is at most `h`, then some
  member of `𝓗` contains `f a (E)` and is disjoint from `f b (E₀)`, where `E₀` contains at least
  `|E| / h` elements.
* `TopComb.AbstractConvexity.exists_inter_nonempty_or_isSeparablePart`: for a function `f` on the
  edges of a large complete `k`-partite hypergraph, either there are `m` vertices in a given part
  such that the hulls of the images of their stars have a common point, or there is a large complete
  `k`-partite subhypergraph such that any `m` vertices of the part contain a separated pair.
* `TopComb.AbstractConvexity.exists_hasWeakColorfulHelly_of_isSeparatingFamily`,
  `TopComb.AbstractConvexity.exists_hasWeakColorfulHelly_of_isSeparable`: **the weak colorful Helly
  theorem**.

An edge of the complete `k`-partite hypergraph with parts of size `t` is a function `ι → Fin t`,
where `ι` has `k` elements, and a subhypergraph is given by injections `Fin s ↪ Fin t`.

## References

* I. Bárány, J. Matoušek, *A fractional Helly theorem for convex lattice sets*, Adv. Math. 174
  (2003), 227–235.
* A. F. Holmsen, Z. Patáková, *The fractional Helly number for separable convexity spaces*,
  arXiv:2412.01445.
-/

@[expose] public section

open Finset TopComb.Piercing

namespace TopComb.AbstractConvexity

variable {X ι : Type*} {C : Convex.ClosureSpace X} {𝓗 : Set (Set X)} {h m n s t : ℕ}

/-! ### Separation of large parts -/

/-- **Separation of large parts** (Lemma 5 of arXiv:2412.01445). Let the Helly number be at most
`h`, and let `𝓗` be a separating family of convex sets. If finitely many functions `f i : E → X`
satisfy `⋂ i, hull (f i (E)) = ∅`, then there are `a ≠ b`, a member `γ` of `𝓗` and a set `E₀` with
at least `|E| / h` elements such that `γ` contains `f a (E)` and is disjoint from `f b (E₀)`.

The hulls of all subfamilies that contain more than `(1 - 1/h) |ι| |E|` of the points `f i e` have a
common point `x₀`. Some `γ` contains a set `f a (E)` but not `x₀`, so at least `|ι| |E| / h` of the
points are outside `γ`. -/
theorem exists_separated_of_iInter_hull_eq_empty (hh : HellyBound C h)
    (h𝓗 : IsSeparatingFamily C 𝓗) {E : Type*} [Fintype ι] [Nonempty ι] [Fintype E] [Nonempty E]
    (f : ι → E → X) (hf : ⋂ i, C.hull (Set.range (f i)) = ∅) :
    ∃ a b, a ≠ b ∧ ∃ γ ∈ 𝓗, (∀ e, f a e ∈ γ) ∧
      ∃ E₀ : Finset E, Fintype.card E ≤ h * #E₀ ∧ ∀ e ∈ E₀, f b e ∉ γ := by
  classical
  let F : ι × E → X := fun p => f p.1 p.2
  let L : Finset (Finset (ι × E)) := {Z | h * #Zᶜ < Fintype.card (ι × E)}
  obtain ⟨x₀, hx₀⟩ : (⋂ Z ∈ L, C.hull (F '' (Z : Set (ι × E)))).Nonempty := by
    refine hh.biInter_nonempty (fun _ _ => C.hull_mem _) fun G hG hGh => ?_
    -- the complements of at most `h` large sets do not cover everything
    obtain ⟨p, hp⟩ : ∃ p, p ∉ G.biUnion fun Z => Zᶜ := by
      by_contra! hall
      have h1 : Fintype.card (ι × E) ≤ ∑ Z ∈ G, #Zᶜ := by
        rw [← card_univ, ← eq_univ_of_forall hall]
        exact card_biUnion_le
      rcases G.eq_empty_or_nonempty with rfl | hGn
      · simp at h1
      · have h2 : ∑ Z ∈ G, h * #Zᶜ < ∑ Z ∈ G, Fintype.card (ι × E) :=
          sum_lt_sum_of_nonempty hGn fun Z hZ => (mem_filter.1 (hG hZ)).2
        rw [← mul_sum, sum_const, smul_eq_mul] at h2
        have h3 := h2.trans_le (Nat.mul_le_mul_right _ hGh)
        exact absurd (Nat.lt_of_mul_lt_mul_left h3) (not_lt.2 h1)
    refine ⟨F p, Set.mem_iInter₂.2 fun Z hZ => C.subset_hull _ ⟨p, ?_, rfl⟩⟩
    by_contra hpZ
    exact hp (mem_biUnion.2 ⟨Z, hZ, mem_compl.2 hpZ⟩)
  obtain ⟨a, ha⟩ : ∃ a, x₀ ∉ C.hull (Set.range (f a)) := by
    by_contra! hall
    exact (hf ▸ Set.mem_iInter.2 hall : x₀ ∈ (∅ : Set X))
  obtain ⟨γ, hγ, haγ, hxγ⟩ := h𝓗.exists_separating _ (Set.finite_range _) x₀ ha
  let D (b : ι) : Finset E := {e | f b e ∉ γ}
  -- at least `|ι| |E| / h` of the points are outside `γ`
  have h1 : Fintype.card (ι × E) ≤ h * ∑ b, #(D b) := by
    let Z : Finset (ι × E) := {p | F p ∈ γ}
    have hZ : Z ∉ L := fun hZ => hxγ (image_hull_subset C (h𝓗.mem_sets γ hγ)
      (fun p hp => (mem_filter.1 (mem_coe.1 hp)).2) (Set.mem_iInter₂.1 hx₀ Z hZ))
    have h2 : #Zᶜ = ∑ b, #(D b) := by
      rw [← card_sigma]
      refine card_nbij' (fun p => ⟨p.1, p.2⟩) (fun p => (p.1, p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simpa [D, Z, F] using hp
      · intro p hp
        simpa [D, Z, F] using hp
      · intro p _
        rfl
      · intro p _
        rfl
    rw [← h2]
    simpa [L] using hZ
  obtain ⟨b, -, hb⟩ : ∃ b ∈ (univ : Finset ι), Fintype.card E ≤ h * #(D b) := by
    refine exists_le_of_sum_le univ_nonempty ?_
    rw [← mul_sum]
    simpa using h1
  refine ⟨a, b, ?_, γ, hγ, fun e => haγ ⟨e, rfl⟩, D b, hb, fun e he => (mem_filter.1 he).2⟩
  rintro rfl
  have h3 : D a = ∅ := filter_eq_empty_iff.2 fun e _ => not_not.2 (haγ ⟨e, rfl⟩)
  rw [h3, card_empty, mul_zero] at hb
  exact Fintype.card_ne_zero (Nat.le_zero.1 hb)

/-! ### Separated pairs in one part of a complete multipartite hypergraph -/

/-- Let `f` be a function on the edges of the complete `k`-partite hypergraph with parts `Fin t`
indexed by `ι`. A set `A` of vertices of the part `i` is *separable* if there are distinct
`u, v ∈ A` and `γ ∈ 𝓗` such that `γ` contains `f e` for all edges `e` through `u` and for no edge
`e` through `v`. -/
def IsSeparablePart (𝓗 : Set (Set X)) (f : (ι → Fin t) → X) (i : ι) (A : Finset (Fin t)) : Prop :=
  ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ ∃ γ ∈ 𝓗, (∀ e, e i = u → f e ∈ γ) ∧ ∀ e, e i = v → f e ∉ γ

/-- Separability is inherited by complete multipartite subhypergraphs. -/
theorem IsSeparablePart.comp {f : (ι → Fin t) → X} {i : ι} {A : Finset (Fin s)}
    {φ : ι → Fin s ↪ Fin t} (hf : IsSeparablePart 𝓗 f i (A.map (φ i))) :
    IsSeparablePart 𝓗 (fun e => f fun j => φ j (e j)) i A := by
  obtain ⟨u', hu', v', hv', huv, γ, hγ, h1, h2⟩ := hf
  obtain ⟨u, hu, rfl⟩ := mem_map.1 hu'
  obtain ⟨v, hv, rfl⟩ := mem_map.1 hv'
  exact ⟨u, hu, v, hv, fun h => huv (h ▸ rfl), γ, hγ, fun e he => h1 _ (by rw [he]),
    fun e he => h2 _ (by rw [he])⟩

/-- One separation step. The functions `f · w`, `w ∈ A`, on the edges of a complete multipartite
hypergraph with large parts are separated on a subhypergraph with parts of size `s`, if the hulls of
their images have no common point. -/
private theorem exists_separated_step (κ : Type*) [Fintype κ] (h s : ℕ) :
    ∃ t, s ≤ t ∧ ∀ {X : Type*} {C : Convex.ClosureSpace X} {𝓗 : Set (Set X)} {n : ℕ},
      HellyBound C h → IsSeparatingFamily C 𝓗 → ∀ (f : (κ → Fin t) → Fin n → X)
      (A : Finset (Fin n)), A.Nonempty → ⋂ w ∈ A, C.hull (Set.range fun e => f e w) = ∅ →
      ∃ φ : κ → Fin s ↪ Fin t, ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ ∃ γ ∈ 𝓗, ∀ e : κ → Fin s,
        f (fun j => φ j (e j)) u ∈ γ ∧ f (fun j => φ j (e j)) v ∉ γ := by
  classical
  obtain ⟨t, ht⟩ := exists_injective_box κ s (ε := 1 / (h + 1)) (by positivity)
  refine ⟨t + s + 1, by omega, fun {X C 𝓗 n} hh h𝓗 f A hA hf => ?_⟩
  have := hA.to_subtype
  obtain ⟨a, b, hab, γ, hγ, h1, E₀, hE, h2⟩ := exists_separated_of_iInter_hull_eq_empty hh h𝓗
    (fun (w : A) e => f e w) (by rw [← hf, Set.iInter_subtype])
  obtain ⟨φ, hφ⟩ := ht (V := Fin (t + s + 1)) (by rw [Fintype.card_fin]; omega) E₀ (by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    have h3 : Fintype.card (Fin (t + s + 1)) ^ Fintype.card κ ≤ #E₀ * (h + 1) := by
      rw [← Fintype.card_fun]
      refine hE.trans ?_
      rw [mul_comm]
      gcongr
      omega
    exact_mod_cast h3)
  exact ⟨φ, a, a.2, b, b.2, fun h => hab (Subtype.ext h), γ, hγ, fun e => ⟨h1 _, h2 _ (hφ e)⟩⟩

/-- The separation step for all members `A` of a finite family. -/
private theorem exists_separated_family (κ : Type*) [Fintype κ] (h n : ℕ)
    (𝒜 : Finset (Finset (Fin n))) : ∀ s, ∃ t, s ≤ t ∧
      ∀ {X : Type*} {C : Convex.ClosureSpace X} {𝓗 : Set (Set X)},
      HellyBound C h → IsSeparatingFamily C 𝓗 → ∀ (f : (κ → Fin t) → Fin n → X),
      (∀ A ∈ 𝒜, A.Nonempty ∧ ⋂ w ∈ A, C.hull (Set.range fun e => f e w) = ∅) →
      ∃ φ : κ → Fin s ↪ Fin t, ∀ A ∈ 𝒜, ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ ∃ γ ∈ 𝓗, ∀ e : κ → Fin s,
        f (fun j => φ j (e j)) u ∈ γ ∧ f (fun j => φ j (e j)) v ∉ γ := by
  classical
  induction 𝒜 using Finset.induction_on with
  | empty => exact fun s => ⟨s, le_rfl, fun _ _ f _ => ⟨fun _ => .refl _, by simp⟩⟩
  | insert A 𝒜 _ ih =>
    intro s
    obtain ⟨t₁, hst, h1⟩ := ih s
    obtain ⟨t, htt, h2⟩ := exists_separated_step κ h t₁
    refine ⟨t, hst.trans htt, fun {X C 𝓗} hh h𝓗 f hf => ?_⟩
    obtain ⟨hA, hAf⟩ := hf A (mem_insert_self _ _)
    obtain ⟨φ, u, hu, v, hv, huv, γ, hγ, hφ⟩ := h2 hh h𝓗 f A hA hAf
    obtain ⟨ψ, hψ⟩ := h1 hh h𝓗 (fun e w => f (fun j => φ j (e j)) w) fun B hB => by
      obtain ⟨hB1, hB2⟩ := hf B (mem_insert_of_mem hB)
      refine ⟨hB1, Set.subset_empty_iff.1 (hB2 ▸ Set.iInter₂_mono fun w _ => C.hull_mono ?_)⟩
      rintro _ ⟨e, rfl⟩
      exact ⟨_, rfl⟩
    refine ⟨fun j => (ψ j).trans (φ j), fun B hB => ?_⟩
    rcases mem_insert.1 hB with rfl | hB
    · exact ⟨u, hu, v, hv, huv, γ, hγ, fun e => hφ fun j => ψ j (e j)⟩
    · exact hψ B hB

/-- **Intersections or separated pairs** (Lemma 6 of arXiv:2412.01445). For all `h`, `n`, `m ≥ 1`,
a finite index set `ι` and `i ∈ ι` there is `t` such that the following holds in every convexity
space with Helly number at most `h` and separating family `𝓗`. Let `f` be a function on the edges of
the complete multipartite hypergraph with parts `Fin t` indexed by `ι`. Either there is a set `A` of
`m` vertices of the part `i` such that the hulls of the sets `f {e | e i = w}`, `w ∈ A`, have a
common point, or there is a complete multipartite subhypergraph with parts of size `n` such that all
sets of `m` vertices of its part `i` are separable. -/
theorem exists_inter_nonempty_or_isSeparablePart [Fintype ι] (i : ι) (h n : ℕ) (hm : 1 ≤ m) :
    ∃ t, n ≤ t ∧ ∀ {X : Type*} {C : Convex.ClosureSpace X} {𝓗 : Set (Set X)},
      HellyBound C h → IsSeparatingFamily C 𝓗 → ∀ f : (ι → Fin t) → X,
      (∃ A : Finset (Fin t), #A = m ∧ (⋂ w ∈ A, C.hull (f '' {e | e i = w})).Nonempty) ∨
      ∃ φ : ι → Fin n ↪ Fin t, ∀ A : Finset (Fin n), #A = m →
        IsSeparablePart 𝓗 (fun e => f fun j => φ j (e j)) i A := by
  classical
  obtain ⟨t, hnt, ht⟩ := exists_separated_family {j // j ≠ i} h n {A | #A = m} n
  refine ⟨t, hnt, fun {X C 𝓗} hh h𝓗 f => or_iff_not_imp_left.2 fun hf => ?_⟩
  push Not at hf
  let g : ({j // j ≠ i} → Fin t) → Fin n → ι → Fin t := fun e w j =>
    if hj : j = i then Fin.castLE hnt w else e ⟨j, hj⟩
  obtain ⟨φ, hφ⟩ := ht hh h𝓗 (fun e w => f (g e w)) fun A hA => by
    have hAm : #A = m := (mem_filter.1 hA).2
    refine ⟨card_pos.1 (by omega), Set.subset_empty_iff.1 ?_⟩
    rw [← hf (A.map (Fin.castLEEmb hnt)) (by rw [card_map, hAm])]
    intro x hx
    refine Set.mem_iInter₂.2 fun w' hw' => ?_
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hw'
    refine C.hull_mono ?_ (Set.mem_iInter₂.1 hx w hw)
    rintro _ ⟨e, rfl⟩
    exact ⟨g e w, by simp [g], rfl⟩
  let φ' : ι → Fin n ↪ Fin t := fun j => if hj : j = i then Fin.castLEEmb hnt else φ ⟨j, hj⟩
  have hg (e : ι → Fin n) : (fun j => φ' j (e j)) = g (fun j => φ j (e j)) (e i) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [φ', g]
    · simp [φ', g, hj]
  refine ⟨φ', fun A hA => ?_⟩
  obtain ⟨u, hu, v, hv, huv, γ, hγ, h1⟩ := hφ A (mem_filter.2 ⟨mem_univ _, hA⟩)
  refine ⟨u, hu, v, hv, huv, γ, hγ, fun e he => ?_, fun e he => ?_⟩
  · beta_reduce
    rw [hg, he]
    exact (h1 fun j => e j).1
  · beta_reduce
    rw [hg, he]
    exact (h1 fun j => e j).2

/-- Separated pairs in all parts `i ∈ T` of a subhypergraph with parts of size `s`. -/
private theorem exists_forall_isSeparablePart [Fintype ι] (h : ℕ) (hm : 1 ≤ m) (T : Finset ι) :
    ∀ s, ∃ p, ∀ {X : Type*} {C : Convex.ClosureSpace X} {𝓗 : Set (Set X)},
      HellyBound C h → IsSeparatingFamily C 𝓗 → ∀ f : (ι → Fin p) → X,
      (∀ i, ∀ A : Finset (Fin p), #A = m → ⋂ w ∈ A, C.hull (f '' {e | e i = w}) = ∅) →
      ∃ φ : ι → Fin s ↪ Fin p, ∀ i ∈ T, ∀ A : Finset (Fin s), #A = m →
        IsSeparablePart 𝓗 (fun e => f fun j => φ j (e j)) i A := by
  classical
  induction T using Finset.induction_on with
  | empty => exact fun s => ⟨s, fun _ _ f _ => ⟨fun _ => .refl _, by simp⟩⟩
  | insert i T _ ih =>
    intro s
    obtain ⟨t, -, h1⟩ := exists_inter_nonempty_or_isSeparablePart i h s hm
    obtain ⟨p, hp⟩ := ih t
    refine ⟨p, fun {X C 𝓗} hh h𝓗 f hf => ?_⟩
    obtain ⟨φ, hφ⟩ := hp hh h𝓗 f hf
    obtain ⟨ψ, hψ⟩ := (h1 hh h𝓗 fun e => f fun j => φ j (e j)).resolve_left (by
      rintro ⟨A, hA, x, hx⟩
      have h2 := hf i (A.map (φ i)) (by rw [card_map, hA])
      refine (h2 ▸ Set.mem_iInter₂.2 fun w' hw' => ?_ : x ∈ (∅ : Set X))
      obtain ⟨w, hw, rfl⟩ := mem_map.1 hw'
      refine C.hull_mono ?_ (Set.mem_iInter₂.1 hx w hw)
      rintro _ ⟨e, he, rfl⟩
      exact ⟨_, congrArg (φ i) he, rfl⟩)
    refine ⟨fun j => (ψ j).trans (φ j), fun j hj A hA => ?_⟩
    rcases mem_insert.1 hj with rfl | hj
    · exact hψ A hA
    · exact (hφ j hj (A.map (ψ j)) (by rw [card_map, hA])).comp

/-! ### The weak colorful Helly theorem -/

/-- **The weak colorful Helly theorem**, in terms of the Helly number and a separating family: for
all `h`, `d` and `m ≥ 1` there is `p` such that the following holds in every convexity space with
Helly number at most `h` and with a separating family `𝓗` of convex sets of dual VC dimension at
most `d`. If `F₀, …, F_d` are families of `p` convex sets such that every choice of one member from
each family has a common point, then one of the families contains `m` members with a common point.

Choose a common point `f e` for each choice `e`. If no family contains `m` such members, then there
are two members of each family and sets `γ₀, …, γ_d ∈ 𝓗` that separate the points of the choices
that contain the first one from the points of the choices that contain the second one. The points of
the `2 ^ (d + 1)` choices from these pairs show that `γ₀, …, γ_d` have a complete Venn diagram. -/
theorem exists_hasWeakColorfulHelly_of_isSeparatingFamily (h d : ℕ) (hm : 1 ≤ m) :
    ∃ p, ∀ {X : Type*} {C : Convex.ClosureSpace X} {𝓗 : Set (Set X)}, HellyBound C h →
      IsSeparatingFamily C 𝓗 → DualVCDimLE 𝓗 d → HasWeakColorfulHelly C.sets (d + 1) m p := by
  classical
  obtain ⟨p, hp⟩ := exists_forall_isSeparablePart (ι := Fin (d + 1)) h hm univ m
  refine ⟨p, fun {X C 𝓗} hh h𝓗 hd U hU hUg => ?_⟩
  by_contra! hno
  choose f hf using hUg
  obtain ⟨φ, hφ⟩ := hp hh h𝓗 f fun i A hA => by
    refine Set.subset_empty_iff.1 (hno i A hA ▸ Set.iInter₂_mono fun w _ => ?_)
    refine image_hull_subset C (hU i w) ?_
    rintro e rfl
    exact Set.mem_iInter.1 (hf e) i
  choose u _ v _ huv γ hγ h1 h2 using fun i => hφ i (mem_univ i) univ (by simp)
  refine hd ⟨γ, hγ, fun T => ⟨f fun j => φ j (if j ∈ T then u j else v j), fun i => ?_⟩⟩
  by_cases hi : i ∈ T
  · exact iff_of_true (h1 i (fun j => if j ∈ T then u j else v j) (by simp [hi])) hi
  · exact iff_of_false (h2 i (fun j => if j ∈ T then u j else v j) (by simp [hi])) hi

/-- **The weak colorful Helly theorem for separable convexity spaces** (Proposition 4 of
arXiv:2412.01445, A. F. Holmsen, Z. Patáková): for all `r`, `d` and `m ≥ 1` there is `p` such that
the following holds in every separable convexity space with Radon number at most `r` whose
halfspaces have dual VC dimension at most `d`. If `F₀, …, F_d` are families of `p` convex sets such
that every choice of one member from each family has a common point, then one of the families
contains `m` members with a common point. -/
theorem exists_hasWeakColorfulHelly_of_isSeparable (r d : ℕ) (hm : 1 ≤ m) :
    ∃ p, ∀ {X : Type*} {C : Convex.ClosureSpace X}, IsSeparable C → C.radonNumber 2 ≤ r →
      DualVCDimLE (halfspaces C) d → HasWeakColorfulHelly C.sets (d + 1) m p := by
  obtain ⟨p, hp⟩ := exists_hasWeakColorfulHelly_of_isSeparatingFamily (r - 1) d hm
  exact ⟨p, fun hC hr hd => hp (hellyBound_of_radonNumber_le hr) hC.isSeparatingFamily hd⟩

end TopComb.AbstractConvexity
