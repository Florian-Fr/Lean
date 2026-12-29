module

public import TopComb.GraphAsymptotics.AuxiliaryWords
public import TopComb.GraphAsymptotics.ConeTorCount
public import TopComb.GraphAsymptotics.MainEstimate
public import TopComb.GraphBraid.ExplodeMonotone

/-!
# The growth of the homology of the auxiliary modules of a graph

Let `Γ` be a connected graph without vertices of degree two, and let `M t` be a family of letter
modules with the two exact sequences at each vertex of degree at least three. For the type `A` on a
set `Q` and the type `S` elsewhere, let `M t` be the module of the tuples of words and multisets for
`Q`. For a set `S` of vertices of degree at least three, let `M_S` be the module for the type `H₁`
on `S` and the type `S` elsewhere. Then the dimensions of `Tor_0(M_S)` for the midpoints of the
edges are, up to small functions, obtained from the numbers `partCount E^S Λ^S c` by the product of
the operators `(d(w) - 1) σ - 1` over `w ∈ S`.

The statements hold for each growth scale for which the modules of the tuples of words and multisets
satisfy bounds. The bounds for the scale of the Betti numbers have the exponent `Λ^i - 1`.

## Main definitions

* `TopComb.Multigraph.HasStarBounds`: **the bounds for the tuples of words and multisets** for a
  growth scale.

## Main results

* `TopComb.Multigraph.hasStarBounds_factorialScale`: the bounds for the scale of the Betti numbers.
* `TopComb.Multigraph.maxInessential_lt_of_lt`: the numbers `Λ^q` for `q < i` are smaller than
  `Λ^i`.
* `TopComb.Multigraph.hasSmallDim_coneTor_kernelType`: the dimensions of `Tor_p` of `M_S` are small
  if `S` has fewer than `i` elements.
* `TopComb.Multigraph.isLittleO_letterDim_kernelType_sub`: **the dimension of `Tor_0` of `M_S` up to
  small functions**, if `S` has `i` elements.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 6.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Module Asymptotics Function
open scoped Classical

universe u

namespace TopComb.GraphAsymptotics

variable {X : Type u} [Fintype X] {I : Type} {F : Type u} [Field F] {M : LetterModule X I F}

/-- `Tor_p` is small for one more vertex if it is small for the given vertices. -/
theorem hasSmallDim_coneTor_cons [∀ c, FiniteDimensional F (M.obj c)] {G : GrowthScale I} {d : ℕ}
    {l : List (ConeDatum X)} (h : ∀ p, HasSmallDim G d ((coneTor l p).obj M)) (v : ConeDatum X)
    (p : ℕ) : HasSmallDim G d ((coneTor (v :: l) p).obj M) := by
  have h1 (N : LetterModule X I F) [∀ c, FiniteDimensional F (N.obj c)] (c) :
      FiniteDimensional F (((killEnds v.ends).obj N).obj c) :=
    inferInstanceAs (FiniteDimensional F (N.obj c))
  cases p with
  | zero => exact HasSmallDim.of_epi (coneTorι l v M 0) (h 0)
  | succ p =>
    have h2 : HasSmallDim G d ((killEnds v.ends).obj ((coneTor l (p + 1)).obj M)) := h (p + 1)
    have h3 : HasSmallDim G d ((vertexSource v).obj ((coneTor l p).obj M)) := (h p).vertexSource v
    refine (h2.add h3).mono fun c => ?_
    exact finrank_le_add_of_exact (function_exact_app (coneTor_cons_exact₃ l v M p) ⟨c⟩)

end TopComb.GraphAsymptotics

namespace TopComb.Multigraph

open GraphAsymptotics

variable {V E : Type u} [Fintype V] [Fintype E] {Γ : Multigraph V E}

/-- A sequence that grows in the positive degrees below `n` and has the value `f 0 < f i` for some
`i ≤ n` satisfies `f q < f i` for all `q < i`. -/
theorem lt_of_lt_of_forall_lt_succ {f : ℕ → ℕ} {q i n : ℕ} (h0 : f 0 < f i) (hn : i ≤ n)
    (h : ∀ j, 1 ≤ j → j < n → f j < f (j + 1)) (hq : q < i) : f q < f i := by
  have h3 (m j : ℕ) (hj : 0 < j) (hm : j + m = i) : f j ≤ f i := by
    induction m generalizing j with
    | zero => exact (congrArg _ hm).le
    | succ m ih => exact (h j hj (by omega)).le.trans (ih (j + 1) (by omega) (by omega))
  rcases Nat.eq_zero_or_pos q with rfl | hq'
  · exact h0
  · exact (h q hq' (by omega)).trans_le (h3 (i - (q + 1)) (q + 1) (by omega) (by omega))

/-- **The numbers `Λ^q` for `q < i` are smaller than `Λ^i`**, if `Λ^i` is positive and the graph is
connected. -/
theorem maxInessential_lt_of_lt [ConnectedSpace Γ.Realization] {q i : ℕ}
    (hi : 0 < Γ.maxInessential i) (hq : q < i) : Γ.maxInessential q < Γ.maxInessential i := by
  have h1 : i ≤ Γ.essentialVertices.card := by
    by_contra! h
    rw [maxInessential, essentialSets_eq_empty h, Finset.sup_empty] at hi
    exact hi.false
  obtain ⟨v, hv⟩ := Finset.card_pos.1 ((Nat.zero_le q).trans_lt (hq.trans_le h1))
  exact lt_of_lt_of_forall_lt_succ (by rwa [maxInessential_zero (mem_essentialVertices.1 hv)]) h1
    (fun _ => maxInessential_lt) hq

/-! ### The bounds for the tuples of words and multisets -/

section Bounds

variable {I : Type} (F : Type u) [Field F]

variable (Γ) in
/-- **The bounds for the tuples of words and multisets**, for a growth scale `G`, a degree `i` and
an exponent `d`. Here `Tor_p` is formed for the midpoints of the edges in the list `l`.
* For the sets `Q` of fewer than `i` vertices of degree at least three, `Tor_p` is small.
* Let `S` be a set of `i` vertices of degree at least three, and let `v ∈ S`. Then either `Tor_p` is
  small for all subsets of `S`, or there are two half-edges at `v` such that for all subsets of `S`
  that contain `v`, `Tor_p` for the midpoints and the pair of these half-edges is small. -/
structure HasStarBounds (G : GrowthScale I) (i d : ℕ) (l : List E) : Prop where
  hasSmallDim_of_card_lt : ∀ Q : Finset V, (∀ v ∈ Q, 3 ≤ Γ.degree v) → Q.card < i → ∀ p,
    HasSmallDim G d ((coneTor (l.map midpointCone) p).obj ((Γ.starPlacement Q).partModule I F))
  hasSmallDim_or_exists : ∀ S ∈ Γ.essentialSets i, ∀ v ∈ S,
    (∀ Q ⊆ S, ∀ p, HasSmallDim G d
      ((coneTor (l.map midpointCone) p).obj ((Γ.starPlacement Q).partModule I F))) ∨
    ∃ h h' : E × Bool, Γ.ends h.1 h.2 = v ∧ Γ.ends h'.1 h'.2 = v ∧ ∀ Q ⊆ S, v ∈ Q → ∀ p,
      HasSmallDim G d ((coneTor (innerCone h h' :: l.map midpointCone) p).obj
        ((Γ.starPlacement Q).partModule I F))

/-- **The bounds for the scale of the Betti numbers**, with the exponent `Λ^i - 1`. -/
theorem hasStarBounds_factorialScale [ConnectedSpace Γ.Realization] (h2 : ∀ v, Γ.degree v ≠ 2)
    (hV : ∀ v, ∃ e b, Γ.ends e b = v) {l : List E} (hl : l.Nodup) (hl' : ∀ e, e ∈ l) {i : ℕ}
    (hi : 0 < Γ.maxInessential i) :
    Γ.HasStarBounds F (factorialScale I) i (Γ.maxInessential i - 1) l where
  hasSmallDim_of_card_lt Q hQ hQ' p :=
    GrowthScale.IsSmall.of_le (hasSmallDim_coneTor_star (Q : Set V) h2 hV hl hl' p)
      (Nat.le_sub_one_of_lt ((numInessential_le_maxInessential
        (mem_essentialSets.2 ⟨hQ, rfl⟩)).trans_lt (maxInessential_lt_of_lt hi hQ')))
  hasSmallDim_or_exists S hS v hv := by
    obtain ⟨hS', hc⟩ := mem_essentialSets.1 hS
    by_cases hmax : Γ.numInessential S = Γ.maxInessential i
    · obtain ⟨h, h', hh, hh', hne, hint⟩ := exists_isIntervalEdge h2 hS' (hc ▸ hmax)
        (hmax ▸ hi) hv
      refine .inr ⟨h, h', hh, hh', fun Q hQ _ p => ?_⟩
      rw [← hmax]
      exact hasSmallDim_coneTor_innerCone h2 hV hl hl' (Finset.coe_subset.2 hQ) hne hint p
    · exact .inl fun Q hQ p =>
        GrowthScale.IsSmall.of_le (hasSmallDim_coneTor_star (Q : Set V) h2 hV hl hl' p)
          (Nat.le_sub_one_of_lt ((numInessential_mono hV (Finset.coe_subset.2 hQ)).trans_lt
            (lt_of_le_of_ne (numInessential_le_maxInessential hS) hmax)))

end Bounds

omit [Fintype V] in
theorem kernelType_ne_sets {S : Finset V} {v : V} : kernelType S v ≠ .sets ↔ v ∈ S := by
  by_cases h : v ∈ S <;> simp [kernelType, h]

omit [Fintype V] in
theorem kernelType_eq_kernel {S : Finset V} {v : V} : kernelType S v = .kernel ↔ v ∈ S := by
  by_cases h : v ∈ S <;> simp [kernelType, h]

omit [Fintype V] in
theorem kernelType_ne_image {S : Finset V} {v : V} : kernelType S v ≠ .image := by
  by_cases h : v ∈ S <;> simp [kernelType, h]

section Family

variable {I : Type} {F : Type u} [Field F] {w : V → ConeDatum ((E × Bool) × Bool)}
  {M : (V → StarType) → LetterModule ((E × Bool) × Bool) I F} {L : List V}
  (hw : ∀ v, 3 ≤ Γ.degree v → IsStarDatum (fun h : E × Bool => Γ.ends h.1 h.2) v (w v))
  (hL : ∀ v, v ∈ L ↔ 3 ≤ Γ.degree v) (hM : IsStarFamily w M L)
  (e : ∀ Q : Finset V, M (wordsType Q) ≅
    (killEnds (Γ.starInnerEnds Q)).obj ((Γ.starPlacement Q).partModule I F))
  {l : List E}

include e in
theorem finiteDimensional_wordsType (Q : Finset V) (c) :
    FiniteDimensional F ((M (wordsType Q)).obj c) :=
  have : FiniteDimensional F (((killEnds (Γ.starInnerEnds Q)).obj
      ((Γ.starPlacement Q).partModule I F)).obj c) :=
    inferInstanceAs (FiniteDimensional F (((Γ.starPlacement Q).partModule I F).obj c))
  finiteDimensional_of_iso (e Q).symm c

omit [Fintype V] [Fintype E] in
theorem disjoint_midpointCone_starInnerEnds (Q : Set V) {x : ConeDatum ((E × Bool) × Bool)}
    (hx : x ∈ l.map midpointCone) : Disjoint x.ends (Γ.starInnerEnds Q) := by
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
  rw [Set.disjoint_left]
  rintro _ ⟨b, rfl⟩ ⟨-, h⟩
  cases h

include e in
/-- `Tor_p` for the type `A` on `Q` and the type `S` elsewhere has the dimension of `Tor_p` for the
tuples of words and multisets, if the ends in the list are not killed. -/
theorem letterDim_coneTor_wordsType (Q : Finset V) {l : List (ConeDatum ((E × Bool) × Bool))}
    (hl : ∀ x ∈ l, Disjoint x.ends (Γ.starInnerEnds Q)) (p : ℕ) (c) :
    letterDim ((coneTor l p).obj (M (wordsType Q))) c =
      letterDim ((coneTor l p).obj ((Γ.starPlacement Q).partModule I F)) c :=
  letterDim_congr ((coneTor _ p).mapIso (e Q) ≪≫ coneTorKillIso hl p _) c

include hw hL in
omit [Fintype V] [Fintype E] in
theorem disjoint_midpointCone_ends {v : V} (hv : v ∈ L) {x : ConeDatum ((E × Bool) × Bool)}
    (hx : x ∈ l.map midpointCone) : Disjoint x.ends (w v).ends := by
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
  rw [Set.disjoint_left, (hw v ((hL v).1 hv)).ends_eq]
  rintro _ ⟨b, rfl⟩ ⟨-, h⟩
  cases h

variable {G : GrowthScale I} {i d : ℕ} (hb : Γ.HasStarBounds F G i d l) {S : Finset V}
  (hS : ∀ v ∈ S, 3 ≤ Γ.degree v)
include hw hL hM e hb hS

omit hw hL hM in
/-- The bound for the type `A` on a set with fewer than `i` elements. -/
theorem hasSmallDim_coneTor_wordsType (hS' : S.card < i) (p : ℕ) :
    HasSmallDim G d ((coneTor (l.map midpointCone) p).obj (M (wordsType S))) :=
  (hb.hasSmallDim_of_card_lt S hS hS' p).mono fun _ =>
    (letterDim_coneTor_wordsType e S (fun _ => disjoint_midpointCone_starInnerEnds _) p _).le

/-- **The bound for the type `H₁`** on a set with fewer than `i` elements. -/
theorem hasSmallDim_coneTor_kernelType (hS' : S.card < i) (p : ℕ) :
    HasSmallDim G d ((coneTor (l.map midpointCone) p).obj (M (kernelType S))) := by
  refine hM.hasSmallDim_coneTor (finiteDimensional_wordsType e) (fun v => ?_) (fun v hv x hx => ?_)
    (fun Q hQ p => ?_) p
  · by_cases h : v ∈ S
    · exact .inl ((hL v).2 (hS v h))
    · exact .inr (.inr (by simp [kernelType, h]))
  · have h := kernelType_eq_kernel.1 (hv.resolve_right kernelType_ne_image)
    exact disjoint_midpointCone_ends hw hL ((hL v).2 (hS v h)) hx
  · have h : Q ⊆ S := fun v hv => kernelType_ne_sets.1 (hQ v hv)
    exact hasSmallDim_coneTor_wordsType e hb (fun v hv => hS v (h hv))
      ((Finset.card_le_card h).trans_lt hS') p

/-- **The dimension of `Tor_0` for the type `H₁` on a set with `i` elements**, up to small
functions. -/
theorem isLittleO_letterDim_kernelType_sub (h2 : ∀ v, Γ.degree v ≠ 2)
    (hV : ∀ v, ∃ e b, Γ.ends e b = v) (hl : l.Nodup) (hl' : ∀ e, e ∈ l)
    (hr : ∀ v, 3 ≤ Γ.degree v → Fintype.card (w v).index = Γ.degree v - 1) (hS' : S.card = i) :
    ((fun c => (letterDim ((coneTor (l.map midpointCone) 0).obj (M (kernelType S))) ⟨c⟩ : ℝ)) -
      multisetShiftFactors (fun v => (Γ.degree v : ℝ) - 1) S fun c =>
        (partCount (Γ.numEssential S) (Γ.numInessential S) c : ℝ)) =o[G.filter] G.scale d := by
  have hval : (fun c => (letterDim ((coneTor (l.map midpointCone) 0).obj
      (M (wordsType S))) ⟨c⟩ : ℝ)) = fun c =>
        (partCount (Γ.numEssential S) (Γ.numInessential S) c : ℝ) := funext fun c =>
    congrArg Nat.cast ((letterDim_coneTor_wordsType e S
      (fun _ => disjoint_midpointCone_starInnerEnds _) 0 _).trans
        (letterDim_coneTor_star_zero_eq_partCount h2 hV hl hl' ⟨c⟩))
  have hfin (Q : Finset V) (c) := finiteDimensional_wordsType e Q c
  have hsmall (v : V) (hv : v ∈ S) (Q : Finset V) (hQ : Q ⊆ S) (hv' : v ∉ Q) (p : ℕ) :
      HasSmallDim G d ((coneTor (l.map midpointCone) p).obj (M (wordsType Q))) :=
    hasSmallDim_coneTor_wordsType e hb (fun v hv => hS v (hQ hv))
      (hS' ▸ Finset.card_lt_card ((Finset.ssubset_iff_of_subset hQ).2 ⟨v, hv, hv'⟩)) p
  rw [← hval]
  refine hM.isLittleO_letterDim_sub hfin S (fun v => kernelType_eq_kernel.symm)
    (fun v => kernelType_ne_sets.symm) (fun v hv => ?_) (fun v hv => ?_)
    (fun v => kernelType_ne_image) (fun v hv x hx => ?_) (fun v hv Q hQ hv' => ?_) fun v hv => ?_
  all_goals rw [kernelType_eq_kernel] at hv
  · rw [hr v (hS v hv), Nat.cast_pred ((Nat.zero_lt_succ 2).trans_le (hS v hv))]
  · exact (hL v).2 (hS v hv)
  · exact disjoint_midpointCone_ends hw hL ((hL v).2 (hS v hv)) hx
  · exact hsmall v hv Q (fun u hu => kernelType_ne_sets.1 (hQ u hu)) hv'
  rcases hb.hasSmallDim_or_exists S (mem_essentialSets.2 ⟨hS, hS'⟩) v hv with
    hall | ⟨h, h', hh, hh', hsm⟩
  · refine ⟨⟨∅, PEmpty, PEmpty.elim, PEmpty.elim, fun k => k.elim, fun k => k.elim⟩,
      fun _ _ _ => Set.empty_disjoint _, fun N c => ?_, fun Q hQ p => ?_⟩
    · rintro _ ⟨z, rfl⟩
      rw [vertexLinear_apply]
      exact Submodule.sum_mem _ fun k _ => k.elim
    · exact hasSmallDim_coneTor_cons (fun p => (hall Q (fun u hu =>
        kernelType_ne_sets.1 (hQ u hu)) p).mono fun _ => (letterDim_coneTor_wordsType e Q
          (fun _ => disjoint_midpointCone_starInnerEnds _) p _).le) _ p
  · refine ⟨innerCone h h', fun u hu huv => ?_, fun N c => ?_, fun Q hQ p => ?_⟩
    · rw [kernelType_eq_kernel] at hu
      rw [Set.disjoint_left, (hw u (hS u hu)).ends_eq]
      rintro _ ⟨b, rfl⟩ ⟨h3, -⟩
      cases b
      exacts [huv (h3.symm.trans hh), huv (h3.symm.trans hh')]
    · rintro _ ⟨z, rfl⟩
      rw [vertexLinear_apply]
      refine Submodule.sum_mem _ fun k _ => actionMap_sub_mem_range (hw v (hS v hv)) N ?_ ?_ _
      all_goals rw [(hw v (hS v hv)).ends_eq]
      exacts [⟨hh, rfl⟩, ⟨hh', rfl⟩]
    · have hQ' : Q ⊆ S := fun u hu => kernelType_ne_sets.1 (hQ u hu)
      by_cases hv' : v ∈ Q
      · refine (hsm Q hQ' hv' p).mono fun c =>
          (letterDim_coneTor_wordsType e Q (fun x hx => ?_) p _).le
        rcases List.mem_cons.1 hx with rfl | hx
        · rw [Set.disjoint_left]
          rintro _ ⟨b, rfl⟩ ⟨h3, -⟩
          refine h3.1 ?_
          cases b
          exacts [(show _ = v from hh) ▸ hv', (show _ = v from hh') ▸ hv']
        · exact disjoint_midpointCone_starInnerEnds _ hx
      · exact hasSmallDim_coneTor_cons (hsmall v hv Q hQ' hv') _ p

end Family

end TopComb.Multigraph
