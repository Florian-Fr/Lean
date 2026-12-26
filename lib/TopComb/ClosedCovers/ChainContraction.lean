module

public import Mathlib.Data.List.Sort
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.LocallyFinite

/-!
# Successive contractions of the intersections of a cover

Let `A i`, `i ∈ ι`, be finitely many subsets of a space `X` such that every nonempty intersection
`A_J = ⋂ i ∈ J, A i` is contractible. The points of the cube `Finset ι → [0, 1]` are used as
weights of the sets `J` of indices. For weights `s` whose support is a chain of nonempty sets and
for a point `x` that lies in `A_J` for all `J` in the support, contract `x` successively: first by
the weight `s J` along the contraction of `A_J` for the largest `J` in the support, then for the
second largest one, and so on. This is possible, since `A_J ⊆ A_J'` for `J' ⊆ J`.

The result `F x s` (`TopComb.ClosedCovers.exists_chainContraction`) is a continuous function of the
pair `(x, s)`; it is `x` for `s = 0`; it does not depend on `x` if some weight is `1`, since at this
place all points of `A_J` are moved to the same point; and it lies in `A i` if `i` is an element of
all `J` in the support.
-/

public section

open Set Topology unitInterval

namespace TopComb.ClosedCovers

variable {X ι : Type*}

/-- The pairs `(x, s)` of a point and a system of weights such that the sets with weight different
from `0` belong to `c`, and `x ∈ A i` for all `i ∈ J ∈ c`. -/
@[expose] def chainDomain (A : ι → Set X) (c : Finset (Finset ι)) : Set (X × (Finset ι → I)) :=
  {p | (∀ J ∉ c, p.2 J = 0) ∧ ∀ J ∈ c, p.1 ∈ ⋂ i ∈ J, A i}

theorem mem_chainDomain {A : ι → Set X} {c : Finset (Finset ι)} {p : X × (Finset ι → I)} :
    p ∈ chainDomain A c ↔ (∀ J ∉ c, p.2 J = 0) ∧ ∀ J ∈ c, p.1 ∈ ⋂ i ∈ J, A i := Iff.rfl

/-- A chain of nonempty finite sets. -/
@[expose] def IsNonemptyChain (c : Finset (Finset ι)) : Prop :=
  (∀ J ∈ c, J.Nonempty) ∧ IsChain (· ⊆ ·) (c : Set (Finset ι))

theorem isClosed_chainDomain [TopologicalSpace X] {A : ι → Set X} (hA : ∀ i, IsClosed (A i))
    (c : Finset (Finset ι)) : IsClosed (chainDomain A c) := by
  have : chainDomain A c = (⋂ J, ⋂ (_ : J ∉ c), {p : X × (Finset ι → I) | p.2 J = 0}) ∩
      ⋂ J ∈ c, ⋂ i ∈ J, (Prod.fst ⁻¹' A i : Set (X × (Finset ι → I))) := by
    ext p
    simp [chainDomain]
  rw [this]
  refine (isClosed_iInter fun J => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const).inter
    (isClosed_iInter fun J => isClosed_iInter fun _ => isClosed_iInter fun i => isClosed_iInter
      fun _ => (hA i).preimage continuous_fst)
  exact (continuous_apply J).comp continuous_snd

section Contraction

variable [TopologicalSpace X] {A : ι → Set X}

/-- A contraction of `S`, extended to a function on the ambient space. -/
private theorem exists_step (S : Set X) (hS : S.Nonempty → ContractibleSpace S) :
    ∃ h : X → I → X, (∀ x, h x 0 = x) ∧ (∀ x ∈ S, ∀ t, h x t ∈ S) ∧
      (∀ x ∈ S, ∀ y ∈ S, h x 1 = h y 1) ∧
      ContinuousOn (fun p : X × I => h p.1 p.2) (S ×ˢ univ) := by
  classical
  by_cases hne : S.Nonempty
  · have := hS hne
    obtain ⟨a, ⟨H⟩⟩ := id_nullhomotopic S
    refine ⟨fun x t => if hx : x ∈ S then (H (t, ⟨x, hx⟩)).1 else x, fun x => ?_, fun x hx t => ?_,
      fun x hx y hy => ?_, ?_⟩
    · by_cases hx : x ∈ S <;> simp [hx]
    · simp only [hx, dite_true]
      exact (H (t, ⟨x, hx⟩)).2
    · simp [hx, hy]
    · rw [continuousOn_iff_continuous_domRestrict]
      have : Continuous fun p : ↥(S ×ˢ (univ : Set I)) => (H (p.1.2, ⟨p.1.1, p.2.1⟩)).1 := by
        fun_prop
      refine this.congr fun p => ?_
      have hp : p.1.1 ∈ S := p.2.1
      simp [Set.domRestrict, hp]
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨fun x _ => x, fun _ => rfl, by simp, by simp, continuousOn_fst⟩

/-- **Successive contractions.** Let every nonempty intersection `A_J = ⋂ i ∈ J, A i` with
nonempty `J` be contractible. There is a function `F` of a point and of weights of the finite sets
of indices that is continuous on `chainDomain A c` for every chain `c` of nonempty sets and such
that `F x 0 = x`, such that `F x s` does not depend on `x` if some weight is `1`, and such that
`F x s ∈ A i` if `i` is an element of all sets in a nonempty chain that contains the support. -/
theorem exists_chainContraction [Finite ι]
    (hcontr : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, A i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ J, A i)) :
    ∃ F : X → (Finset ι → I) → X, (∀ x, F x 0 = x) ∧
      (∀ c, IsNonemptyChain c →
        ContinuousOn (fun p : X × (Finset ι → I) => F p.1 p.2) (chainDomain A c)) ∧
      (∀ c, IsNonemptyChain c → ∀ x y s, (x, s) ∈ chainDomain A c → (y, s) ∈ chainDomain A c →
        (∃ J, s J = 1) → F x s = F y s) ∧
      ∀ c, IsNonemptyChain c → ∀ x s, (x, s) ∈ chainDomain A c → ∀ i, (∀ J ∈ c, i ∈ J) →
        c.Nonempty → F x s ∈ A i := by
  classical
  have := Fintype.ofFinite ι
  choose h h0 hmem h1 hcont using fun J : {J : Finset ι // J.Nonempty} =>
    exists_step (⋂ i ∈ J.1, A i) (hcontr J J.2)
  let g : Finset ι → X → I → X := fun J x t => if hJ : J.Nonempty then h ⟨J, hJ⟩ x t else x
  have g0 : ∀ J x, g J x 0 = x := fun J x => by
    by_cases hJ : J.Nonempty <;> simp [g, hJ, h0]
  have gmem : ∀ J, J.Nonempty → ∀ x ∈ ⋂ i ∈ J, A i, ∀ t, g J x t ∈ ⋂ i ∈ J, A i :=
    fun J hJ x hx t => by simpa only [g, hJ, dite_true] using hmem ⟨J, hJ⟩ x hx t
  have g1 : ∀ J, J.Nonempty → ∀ x ∈ ⋂ i ∈ J, A i, ∀ y ∈ ⋂ i ∈ J, A i, g J x 1 = g J y 1 :=
    fun J hJ x hx y hy => by simpa only [g, hJ, dite_true] using h1 ⟨J, hJ⟩ x hx y hy
  have gcont : ∀ J, J.Nonempty →
      ContinuousOn (fun p : X × I => g J p.1 p.2) ((⋂ i ∈ J, A i) ×ˢ univ) := fun J hJ => by
    simpa only [g, hJ, dite_true] using hcont ⟨J, hJ⟩
  let step : (Finset ι → I) → X → Finset ι → X := fun s x J => g J x (s J)
  -- the invariant: the point lies in `A_J` for all sets of the chain that are still to come
  have hinv : ∀ c, IsNonemptyChain c → ∀ (J : Finset ι) (L : List (Finset ι)),
      (∀ J' ∈ L, J'.card ≤ J.card) → ∀ s : Finset ι → I, (∀ J ∉ c, s J = 0) → ∀ x,
      (∀ J' ∈ J :: L, J' ∈ c → x ∈ ⋂ i ∈ J', A i) →
      ∀ J' ∈ L, J' ∈ c → step s x J ∈ ⋂ i ∈ J', A i := by
    intro c hc J L hL s hs x hx J' hJ' hJ'c
    by_cases hJ : J ∈ c
    · have hsub : J' ⊆ J := by
        rcases hc.2.total hJ hJ'c with h | h
        · exact (Finset.eq_of_subset_of_card_le h (hL J' hJ')).ge
        · exact h
      have := gmem J (hc.1 J hJ) x (hx J List.mem_cons_self hJ) (s J)
      exact biInter_subset_biInter_left hsub this
    · have : step s x J = x := by simp only [step, hs J hJ, g0]
      rw [this]
      exact hx J' (List.mem_cons_of_mem _ hJ') hJ'c
  have key1 : ∀ c, IsNonemptyChain c → ∀ L : List (Finset ι),
      L.Pairwise (fun J J' => J'.card ≤ J.card) → ∀ (S : Set (X × (Finset ι → I)))
      (y : X × (Finset ι → I) → X), ContinuousOn y S → (∀ p ∈ S, ∀ J ∉ c, p.2 J = 0) →
      (∀ p ∈ S, ∀ J ∈ L, J ∈ c → y p ∈ ⋂ i ∈ J, A i) →
      ContinuousOn (fun p => L.foldl (step p.2) (y p)) S := by
    intro c hc L
    induction L with
    | nil => exact fun _ S y hy _ _ => hy
    | cons J L ih =>
      intro hL S y hy hs hyA
      rw [List.pairwise_cons] at hL
      refine ih hL.2 S (fun p => step p.2 (y p) J) ?_ hs fun p hp =>
        hinv c hc J L hL.1 p.2 (hs p hp) (y p) (hyA p hp)
      by_cases hJ : J ∈ c
      · refine (gcont J (hc.1 J hJ)).comp (f := fun p : X × (Finset ι → I) => (y p, p.2 J))
          (hy.prodMk ?_) fun p hp => ⟨hyA p hp J List.mem_cons_self hJ, mem_univ _⟩
        exact ((continuous_apply J).comp continuous_snd).continuousOn
      · exact hy.congr fun p hp => by simp only [step, hs p hp J hJ, g0]
  have key2 : ∀ c, IsNonemptyChain c → ∀ L : List (Finset ι),
      L.Pairwise (fun J J' => J'.card ≤ J.card) → ∀ s : Finset ι → I, (∀ J ∉ c, s J = 0) →
      (∃ J ∈ L, s J = 1) → ∀ x y, (∀ J ∈ L, J ∈ c → x ∈ ⋂ i ∈ J, A i) →
      (∀ J ∈ L, J ∈ c → y ∈ ⋂ i ∈ J, A i) → L.foldl (step s) x = L.foldl (step s) y := by
    intro c hc L
    induction L with
    | nil => simp
    | cons J L ih =>
      intro hL s hs hone x y hx hy
      rw [List.pairwise_cons] at hL
      rw [List.foldl_cons, List.foldl_cons]
      by_cases hJ1 : s J = 1
      · have hJ : J ∈ c := by
          by_contra hJ
          exact zero_ne_one ((hs J hJ).symm.trans hJ1)
        congr 1
        simp only [step, hJ1]
        exact g1 J (hc.1 J hJ) x (hx J List.mem_cons_self hJ) y (hy J List.mem_cons_self hJ)
      · refine ih hL.2 s hs ?_ _ _ (hinv c hc J L hL.1 s hs x hx) (hinv c hc J L hL.1 s hs y hy)
        obtain ⟨J', hJ', h'⟩ := hone
        rcases List.mem_cons.1 hJ' with rfl | hJ'
        · exact absurd h' hJ1
        · exact ⟨J', hJ', h'⟩
  have key3 : ∀ c, IsNonemptyChain c → ∀ i, (∀ J ∈ c, i ∈ J) → ∀ L : List (Finset ι),
      L.Pairwise (fun J J' => J'.card ≤ J.card) → ∀ s : Finset ι → I, (∀ J ∉ c, s J = 0) →
      ∀ x, x ∈ A i → (∀ J ∈ L, J ∈ c → x ∈ ⋂ i ∈ J, A i) → L.foldl (step s) x ∈ A i := by
    intro c hc i hi L
    induction L with
    | nil => exact fun _ _ _ x hx _ => hx
    | cons J L ih =>
      intro hL s hs x hxi hx
      rw [List.pairwise_cons] at hL
      refine ih hL.2 s hs _ ?_ (hinv c hc J L hL.1 s hs x hx)
      by_cases hJ : J ∈ c
      · exact mem_iInter₂.1 (gmem J (hc.1 J hJ) x (hx J List.mem_cons_self hJ) (s J)) i (hi J hJ)
      · simpa only [step, hs J hJ, g0] using hxi
  -- all sets of indices, larger ones first
  obtain ⟨L, hL, hall⟩ : ∃ L : List (Finset ι), L.Pairwise (fun J J' => J'.card ≤ J.card) ∧
      ∀ J, J ∈ L := by
    have : Std.Total fun J J' : Finset ι => J'.card ≤ J.card := ⟨fun J J' => le_total _ _⟩
    have : IsTrans (Finset ι) fun J J' => J'.card ≤ J.card := ⟨fun _ _ _ h h' => h'.trans h⟩
    exact ⟨Finset.univ.toList.insertionSort (fun J J' => J'.card ≤ J.card),
      List.pairwise_insertionSort _ _, fun J => (List.mem_insertionSort _).2 (by simp)⟩
  refine ⟨fun x s => L.foldl (step s) x, fun x => ?_, fun c hc => ?_, fun c hc x y s hx hy h => ?_,
    fun c hc x s hx i hi hne => ?_⟩
  · clear hL hall
    induction L with
    | nil => rfl
    | cons J L ih => simp [step, g0]
  · exact key1 c hc L hL _ Prod.fst continuousOn_fst (fun p hp => hp.1) fun p hp J _ => hp.2 J
  · obtain ⟨J, hJ⟩ := h
    exact key2 c hc L hL s hx.1 ⟨J, hall J, hJ⟩ x y (fun J _ => hx.2 J) fun J _ => hy.2 J
  · obtain ⟨J, hJ⟩ := hne
    exact key3 c hc i hi L hL s hx.1 x (mem_iInter₂.1 (hx.2 J hJ) i (hi J hJ)) fun J _ => hx.2 J

end Contraction

end TopComb.ClosedCovers
