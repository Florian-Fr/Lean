module

public import TopComb.AcyclicCat.HallTheorem
public import TopComb.CohenMacaulay.TopHomology
public import TopComb.LefschetzFixedPoint.SimplicialTrace
public import TopComb.PosetHomology.GroupAction
public import TopComb.Simplicial.Homology.RedHomVanishing

/-!
# Fixed points of maps of finite posets

A finite poset `P` is acyclic over a field `k` if the reduced homology of its order complex `Δ(P)`
with coefficients in `k` vanishes. Let `k` be a field of characteristic zero and `P` a finite poset
that is acyclic over `k`.

* `TopComb.exists_apply_eq_of_monotone`: every order-preserving map `f : P → P` has a fixed point.
* `TopComb.mu_fixedPoints_of_monotone`: the poset of the fixed points of `f` with an additional
  least and greatest element has Möbius number `μ(0, 1) = 0`.
* `TopComb.mu_lowerTwoCycles_of_antitone`: for an order-reversing map `g : P → P` the
  same holds for the poset of the elements `x` with `x = g(g(x)) ≤ g(x)`.
* `TopComb.existsUnique_apply_eq_of_antitone`: if there is no `x` with `x = g(g(x)) < g(x)`, then an
  order-reversing map `g` has exactly one fixed point.

These are consequences of the Hopf trace formula. The chains `σ` with `f(σ) = σ` consist of fixed
points of `f`. The chains `σ` with `g(σ) = σ` correspond to the chains `τ` of the elements with
`x = g(g(x)) ≤ g(x)`, by `σ = τ ∪ g(τ)`, and `(-1)^{dim σ}` times the sign of the permutation of `σ`
is `(-1)^{dim τ}`.

* `TopComb.sum_trace_simplicialMap_eq_mu`: for an order-preserving map `f` of any finite poset the
  alternating sum of the traces on the reduced homology is the Möbius number `μ(0, 1)` of the poset
  of the fixed points.
* `TopComb.finsum_faceSign_eq_one_of_isAcyclicBelow`: a simplicial map of a finite acyclic complex
  has a signed number of invariant faces equal to `1`.

## References

* A. Björner, *Topological methods*, in: Handbook of Combinatorics (R. L. Graham, M. Grötschel,
  L. Lovász, eds.), Elsevier, 1995, pp. 1819–1872, Section 3.
* K. Baclawski, A. Björner, *Fixed points in partially ordered sets*, Adv. Math. 31 (1979),
  263–287.
-/

@[expose] public section

open Finset AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
  TauCeti.AbstractSimplicialComplex TopComb.SetChain TopComb.Nerve

namespace TopComb

/-! ### Acyclic complexes -/

/-- **The invariant faces of an acyclic complex.** Let `K` be a finite simplicial complex whose
reduced homology with coefficients in a field of characteristic zero vanishes, and let `f` be a map
of the vertices that maps faces to faces. Then `∑ (-1)^{dim σ} ε(σ) = 1`, where the sum is over the
faces with `f(σ) = σ` and `ε(σ)` is the sign of the permutation of the vertices of `σ`. -/
theorem finsum_faceSign_eq_one_of_isAcyclicBelow {ι : Type*} [d : DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} (k : Type*) [Field k] [CharZero k]
    (hfin : K.faces.Finite) (h : ∀ m, IsAcyclicBelow k K m) {f : ι → ι}
    (hf : ∀ s ∈ K, s.image f ∈ K) :
    ∑ᶠ s ∈ K.faces, (-1) ^ (s.card + 1) * faceSign f s = 1 := by
  obtain ⟨o⟩ := exists_linearOrder ι
  obtain rfl := Subsingleton.elim d o.toDecidableEq
  have hN : ∀ s ∈ K, s.card ≤ hfin.toFinset.sup card :=
    fun s hs => le_sup (hfin.mem_toFinset.2 hs)
  have hne : K ≠ ⊥ := by
    obtain ⟨v, hv⟩ := (h 1).exists_mem
    rintro rfl
    exact hv
  have ht := sum_trace_simplicialMap (k := k) hf hfin hN hne
  rw [sum_eq_zero fun d _ => ?_] at ht
  · have := (Int.cast_injective (α := k)) (ht.symm.trans Int.cast_zero.symm)
    omega
  · have : Subsingleton (RedHom k (augFaces K) d) :=
      subsingleton_redHom_iff.2 (isAcyclicBelow_iff.1 (h (d + 2)) (d + 1) (Nat.lt_succ_self _))
    rw [Subsingleton.elim (RedHom.simplicialMap k (image_mem_augFaces hf) d) 0, map_zero, mul_zero]

section Poset

variable {P : Type*} [PartialOrder P]

/-! ### Subposets and Möbius numbers -/

/-- The order complex of a subset `S` of a poset, as a subcomplex and as the order complex of the
poset `S`, has one reduced Euler characteristic. -/
theorem reducedEulerChar_fullSub_orderComplex (S : Set P) :
    (fullSub (orderComplex P).toPreAbstractSimplicialComplex S).reducedEulerChar =
      (orderComplex S).reducedEulerChar := by
  classical
  have h := map_orderComplex_eq_fullSub (OrderEmbedding.subtype (· ∈ S))
  rw [show Set.range (OrderEmbedding.subtype (· ∈ S)) = S from Subtype.range_coe] at h
  rw [← h, reducedEulerChar_map_of_injective (OrderEmbedding.subtype (· ∈ S)).injective]
  exact toPreAbstractSimplicialComplex_reducedEulerChar _

/-- The order complex of a subset `S` of a poset, as a subcomplex and as the order complex of the
poset `S`, has vanishing reduced homology in the same degrees. -/
theorem isAcyclicBelow_fullSub_orderComplex_iff (R : Type*) [CommRing R] (S : Set P) (m : ℕ) :
    IsAcyclicBelow R (fullSub (orderComplex P).toPreAbstractSimplicialComplex S) m ↔
      IsAcyclicBelow R (orderComplex S).toPreAbstractSimplicialComplex m := by
  classical
  have h := map_orderComplex_eq_fullSub (OrderEmbedding.subtype (· ∈ S))
  rw [show Set.range (OrderEmbedding.subtype (· ∈ S)) = S from Subtype.range_coe] at h
  rw [← h, isAcyclicBelow_map_iff (OrderEmbedding.subtype (· ∈ S)).injective]

/-- **Hall's theorem for a poset with an additional least and greatest element**: the Möbius number
`μ(0, 1)` of `P ∪ {0, 1}` is the reduced Euler characteristic of the order complex of `P`. -/
theorem mu_withBot_withTop_eq_reducedEulerChar (R : Type*) [Ring R]
    [LocallyFiniteOrder (WithBot (WithTop P))] [DecidableEq (WithBot (WithTop P))] :
    IncidenceAlgebra.mu R (⊥ : WithBot (WithTop P)) ⊤ =
      ((orderComplex P).reducedEulerChar : R) := by
  rw [AcyclicCat.mu_eq_reducedEulerChar R bot_lt_top]
  let e : P ↪o WithBot (WithTop P) :=
    (WithTop.coeOrderHom : P ↪o WithTop P).trans WithBot.coeOrderHom
  have he : Set.range e = Set.Ioo ⊥ ⊤ := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨WithBot.bot_lt_coe _, WithBot.coe_lt_coe.2 (WithTop.coe_lt_top p)⟩
    · rintro ⟨h₀, h₁⟩
      obtain ⟨y, rfl⟩ := WithBot.ne_bot_iff_exists.1 h₀.ne'
      obtain ⟨p, rfl⟩ := WithTop.ne_top_iff_exists.1 fun h : y = ⊤ => h₁.ne (congrArg _ h)
      exact ⟨p, rfl⟩
  refine congrArg _ (AcyclicCat.reducedEulerChar_orderComplex_congr ?_)
  rw [← he]
  exact (OrderEmbedding.orderIso (f := e)).symm

/-! ### Order-preserving maps -/

/-- If an order-preserving map `f` maps a finite chain onto itself, then it fixes the elements of
the chain. -/
theorem apply_eq_of_monotone_of_image_eq [DecidableEq P] {f : P → P} (hf : Monotone f)
    {s : Finset P} (hs : ∀ p ∈ s, ∀ q ∈ s, p ≤ q ∨ q ≤ p) (h : s.image f = s) :
    ∀ v ∈ s, f v = v := by
  by_contra! hv
  have hb := bijOn_iff_image_eq.2 h
  obtain ⟨v, hv⟩ := (s.filter fun v => f v ≠ v).exists_minimal
    (hv.imp fun v hv => mem_filter.2 hv)
  obtain ⟨hvs, hfv⟩ := mem_filter.1 hv.prop
  have hlt : ∀ u ∈ s, u < v → f u = u := fun u hu huv => by
    by_contra hfu
    exact hv.not_prop_of_lt huv (mem_filter.2 ⟨hu, hfu⟩)
  rcases hs _ (hb.mapsTo hvs) v hvs with h₁ | h₁
  · exact hfv (hb.injOn (hb.mapsTo hvs) hvs (hlt _ (hb.mapsTo hvs) (h₁.lt_of_ne hfv)))
  · obtain ⟨u, hu, huv⟩ := hb.surjOn hvs
    have hne : u ≠ v := fun e => hfv (e ▸ huv)
    rcases hs u hu v hvs with h₂ | h₂
    · exact hne ((hlt u hu (h₂.lt_of_ne hne)).symm.trans huv)
    · exact hfv (le_antisymm ((hf h₂).trans_eq huv) h₁)

/-- A map of `P` that preserves or reverses the order maps chains to chains. -/
theorem image_mem_orderComplex [DecidableEq P] {f : P → P} (hf : Monotone f ∨ Antitone f) :
    ∀ s ∈ (orderComplex P).toPreAbstractSimplicialComplex,
      s.image f ∈ (orderComplex P).toPreAbstractSimplicialComplex := by
  intro s hs
  obtain ⟨hne, hch⟩ := mem_orderComplex_iff'.1 hs
  refine mem_orderComplex_iff'.2 ⟨hne.image _, fun a ha b hb => ?_⟩
  obtain ⟨a, ha', rfl⟩ := mem_image.1 ha
  obtain ⟨b, hb', rfl⟩ := mem_image.1 hb
  rcases hf with hf | hf
  · exact (hch a ha' b hb').imp (fun h => hf h) fun h => hf h
  · exact (hch a ha' b hb').symm.imp (fun h => hf h) fun h => hf h

/-- **The invariant chains of an order-preserving map.** For an order-preserving map `f` of a finite
poset the sum `∑ (-1)^{dim σ} ε(σ)` over the chains with `f(σ) = σ` is the Euler characteristic of
the order complex of the fixed points of `f`. -/
theorem finsum_faceSign_eq_eulerChar_fixedPoints [Finite P] {f : P → P} (hf : Monotone f) :
    ∑ᶠ s ∈ (orderComplex P).toPreAbstractSimplicialComplex.faces,
      (-1) ^ (s.card + 1) * faceSign f s =
        (orderComplex {p : P // f p = p}).reducedEulerChar + 1 := by
  classical
  have h : (orderComplex {p : P // f p = p}).reducedEulerChar =
      (fullSub (orderComplex P).toPreAbstractSimplicialComplex {p | f p = p}).reducedEulerChar :=
    (reducedEulerChar_fullSub_orderComplex {p | f p = p}).symm
  rw [h, PreAbstractSimplicialComplex.reducedEulerChar_def, sub_add_cancel]
  exact finsum_faceSign_eq_eulerChar_fullSub (Set.toFinite _) fun s hs hfs =>
    apply_eq_of_monotone_of_image_eq hf (mem_orderComplex_iff'.1 hs).2 hfs

variable [Finite P] {k : Type*} [Field k] [CharZero k]

/-- **The fixed points of an order-preserving map** (Björner, *Topological methods*, Section 3). Let
`P` be a finite poset whose order complex has vanishing reduced homology over a field of
characteristic zero. For every order-preserving map `f : P → P` the order complex of the poset
of the fixed points of `f` has reduced Euler characteristic `0`. -/
theorem reducedEulerChar_fixedPoints_of_monotone
    (h : ∀ m, IsAcyclicBelow k (orderComplex P).toPreAbstractSimplicialComplex m) {f : P → P}
    (hf : Monotone f) : (orderComplex {p : P // f p = p}).reducedEulerChar = 0 := by
  classical
  have h₁ := finsum_faceSign_eq_one_of_isAcyclicBelow k (Set.toFinite _) h
    (image_mem_orderComplex (.inl hf))
  rw [finsum_faceSign_eq_eulerChar_fixedPoints hf] at h₁
  omega

/-- **The Möbius number of the poset of fixed points** (Björner, *Topological methods*, Section 3).
Let `f` be an order-preserving map of a finite poset that is acyclic over a field of characteristic
zero. The poset of the fixed points of `f` with an additional least element `0` and greatest element
`1` satisfies `μ(0, 1) = 0`. -/
theorem mu_fixedPoints_of_monotone
    (h : ∀ m, IsAcyclicBelow k (orderComplex P).toPreAbstractSimplicialComplex m) {f : P → P}
    (hf : Monotone f) (R : Type*) [Ring R]
    [LocallyFiniteOrder (WithBot (WithTop {p : P // f p = p}))]
    [DecidableEq (WithBot (WithTop {p : P // f p = p}))] :
    IncidenceAlgebra.mu R (⊥ : WithBot (WithTop {p : P // f p = p})) ⊤ = 0 := by
  rw [mu_withBot_withTop_eq_reducedEulerChar, reducedEulerChar_fixedPoints_of_monotone h hf,
    Int.cast_zero]

/-- **The fixed point theorem for acyclic posets** (K. Baclawski, A. Björner). Every
order-preserving self-map of a finite poset that is acyclic over a field of characteristic zero has
a fixed point. -/
theorem exists_apply_eq_of_monotone
    (h : ∀ m, IsAcyclicBelow k (orderComplex P).toPreAbstractSimplicialComplex m) {f : P → P}
    (hf : Monotone f) : ∃ p, f p = p := by
  classical
  by_contra! hp
  have h₁ := finsum_faceSign_eq_one_of_isAcyclicBelow k (Set.toFinite _) h
    (image_mem_orderComplex (.inl hf))
  refine zero_ne_one (Eq.trans ?_ h₁)
  symm
  refine (finsum_mem_congr rfl fun s hs => ?_).trans (finsum_mem_zero _)
  obtain ⟨⟨v, hv⟩, hch⟩ := mem_orderComplex_iff'.1 hs
  rw [faceSign_of_image_ne fun e => hp v (apply_eq_of_monotone_of_image_eq hf hch e v hv), mul_zero]

/-- A map of a poset, as a map of the vertices of its order complex with a linear extension of the
order. -/
def linearExtensionMap (f : P → P) : LinearExtension P → LinearExtension P := f

omit [Finite P] in
theorem image_linearExtensionMap_mem {f : P → P} (hf : Monotone f ∨ Antitone f) :
    ∀ s ∈ linearOrderComplex P, s.image (linearExtensionMap f) ∈ linearOrderComplex P :=
  fun s hs =>
    let _ : DecidableEq P := (inferInstance : DecidableEq (LinearExtension P))
    image_mem_orderComplex hf s hs

/-- **The Lefschetz number of an order-preserving map** (K. Baclawski, A. Björner; Björner,
*Topological methods*, (13.5)). Let `f` be an order-preserving map of a finite nonempty poset `P`
whose chains have at most `N` elements. The alternating sum of the traces of `f` on the reduced
homology of the order complex is the Möbius number `μ(0, 1)` of the poset of the fixed points of `f`
with an additional least element `0` and greatest element `1`. The signs of the boundary map are
given by a linear extension of the order of `P`. -/
theorem sum_trace_simplicialMap_eq_mu {k : Type*} [Field k] [Nonempty P] {N : ℕ}
    (hN : ∀ s ∈ orderComplex P, s.card ≤ N) {f : P → P} (hf : Monotone f)
    [LocallyFiniteOrder (WithBot (WithTop {p : P // f p = p}))]
    [DecidableEq (WithBot (WithTop {p : P // f p = p}))] :
    ∑ d ∈ range N, (-1 : k) ^ d * LinearMap.trace k (RedHom k (augFaces (linearOrderComplex P)) d)
        (RedHom.simplicialMap k
          (image_mem_augFaces (image_linearExtensionMap_mem (.inl hf))) d) =
      IncidenceAlgebra.mu k (⊥ : WithBot (WithTop {p : P // f p = p})) ⊤ := by
  have hne : linearOrderComplex P ≠ ⊥ := fun h => by
    obtain ⟨p⟩ := ‹Nonempty P›
    have : ({p} : Finset (LinearExtension P)) ∈ linearOrderComplex P :=
      mem_linearOrderComplex_iff.2
        (mem_orderComplex_iff'.2 ⟨singleton_nonempty p, fun a ha b hb =>
          Or.inl ((mem_singleton.1 ha).trans (mem_singleton.1 hb).symm).le⟩)
    rw [h] at this
    exact this
  have hfin : (linearOrderComplex P).faces.Finite :=
    Set.toFinite (α := Finset P) (orderComplex P).faces
  rw [mu_withBot_withTop_eq_reducedEulerChar]
  refine (sum_trace_simplicialMap (k := k) (image_linearExtensionMap_mem (.inl hf)) hfin hN
    hne).trans (congrArg _ ?_)
  have h := finsum_faceSign_eq_eulerChar_fixedPoints hf
  change -1 + (∑ᶠ s ∈ (orderComplex P).toPreAbstractSimplicialComplex.faces,
      (-1) ^ (s.card + 1) * faceSign f s) = _
  rw [h]
  ring

/-! ### Order-reversing maps -/

omit [Finite P]

/-- The elements `x` with `x = g(g(x)) ≤ g(x)` for a map `g : P → P`. -/
def lowerTwoCycles (g : P → P) : Set P := {x | g (g x) = x ∧ x ≤ g x}

section Antitone

variable [DecidableEq P] {g : P → P} (hg : Antitone g)

include hg

private theorem apply_apply_eq {s : Finset P} (hs : ∀ p ∈ s, ∀ q ∈ s, p ≤ q ∨ q ≤ p)
    (h : s.image g = s) : ∀ v ∈ s, g (g v) = v :=
  apply_eq_of_monotone_of_image_eq (f := g ∘ g) (hg.comp hg) hs (by rw [← image_image, h, h])

open Classical in
private theorem filter_union_image {s : Finset P} (hs : ∀ p ∈ s, ∀ q ∈ s, p ≤ q ∨ q ≤ p)
    (h : s.image g = s) : s.filter (· ∈ lowerTwoCycles g) ∪
      (s.filter (· ∈ lowerTwoCycles g)).image g = s := by
  have hgs : ∀ x ∈ s, g x ∈ s := fun x hx => h.subset (mem_image_of_mem g hx)
  have hgg := apply_apply_eq hg hs h
  refine Subset.antisymm (union_subset (filter_subset _ _) fun x hx => ?_) fun x hx => ?_
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    exact hgs y (mem_filter.1 hy).1
  · rcases hs x hx _ (hgs x hx) with h₁ | h₁
    · exact mem_union_left _ (mem_filter.2 ⟨hx, hgg x hx, h₁⟩)
    · exact mem_union_right _ (mem_image.2 ⟨g x, mem_filter.2 ⟨hgs x hx, by rw [hgg x hx], by
        rwa [hgg x hx]⟩, hgg x hx⟩)

private theorem union_image_isChain {t : Finset P} (ht : ∀ p ∈ t, ∀ q ∈ t, p ≤ q ∨ q ≤ p)
    (h : ∀ p ∈ t, p ∈ lowerTwoCycles g) :
    ∀ p ∈ t ∪ t.image g, ∀ q ∈ t ∪ t.image g, p ≤ q ∨ q ≤ p := by
  have key : ∀ p ∈ t, ∀ q ∈ t, p ≤ g q := fun p hp q hq => by
    rcases ht p hp q hq with h₁ | h₁
    · exact h₁.trans (h q hq).2
    · exact (h p hp).2.trans (hg h₁)
  intro p hp q hq
  rcases mem_union.1 hp with hp | hp <;> rcases mem_union.1 hq with hq | hq
  · exact ht p hp q hq
  · obtain ⟨q, hq', rfl⟩ := mem_image.1 hq
    exact .inl (key p hp q hq')
  · obtain ⟨p, hp', rfl⟩ := mem_image.1 hp
    exact .inr (key q hq p hp')
  · obtain ⟨p, hp', rfl⟩ := mem_image.1 hp
    obtain ⟨q, hq', rfl⟩ := mem_image.1 hq
    exact (ht p hp' q hq').symm.imp (fun h => hg h) fun h => hg h

omit hg in
private theorem image_union_image {t : Finset P} (h : ∀ p ∈ t, p ∈ lowerTwoCycles g) :
    (t ∪ t.image g).image g = t ∪ t.image g := by
  rw [image_union, image_image, union_comm]
  congr 1
  refine (image_congr fun x hx => (h x hx).1).trans image_id

omit hg in
open Classical in
private theorem filter_union_image_eq {t : Finset P} (h : ∀ p ∈ t, p ∈ lowerTwoCycles g) :
    (t ∪ t.image g).filter (· ∈ lowerTwoCycles g) = t := by
  refine Subset.antisymm (fun x hx => ?_) fun x hx => mem_filter.2 ⟨mem_union_left _ hx, h x hx⟩
  obtain ⟨hx, hx'⟩ := mem_filter.1 hx
  rcases mem_union.1 hx with hx | hx
  · exact hx
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    have h₁ : g y ≤ y := hx'.2.trans_eq (h y hy).1
    rwa [le_antisymm h₁ (h y hy).2]

omit hg in
/-- The sign of an involution of the set `t ∪ g(t)`. -/
private theorem neg_one_pow_mul_faceSign {t : Finset P} (h : ∀ p ∈ t, p ∈ lowerTwoCycles g) :
    (-1) ^ ((t ∪ t.image g).card + 1) * faceSign g (t ∪ t.image g) = (-1) ^ (t.card + 1) := by
  classical
  have hb := bijOn_iff_image_eq.2 (image_union_image h)
  have hgg : ∀ x ∈ t ∪ t.image g, g (g x) = x := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · exact (h x hx).1
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      rw [(h y hy).1]
  have hinj : Set.InjOn g t := fun x hx y hy hxy => by
    rw [← (h x hx).1, hxy, (h y hy).1]
  -- the elements of `t` that are not fixed
  let u := t.filter fun x => g x ≠ x
  have hdis : Disjoint t (u.image g) := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
    obtain ⟨hy, hne⟩ := mem_filter.1 hy
    exact hne (le_antisymm ((h _ hx).2.trans_eq (h y hy).1) (h y hy).2)
  have hunion : t ∪ t.image g = t ∪ u.image g := by
    refine Subset.antisymm (union_subset subset_union_left fun x hx => ?_)
      (union_subset_union_right (image_subset_image (filter_subset _ _)))
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    by_cases hfix : g y = y
    · exact mem_union_left _ (hfix.symm ▸ hy)
    · exact mem_union_right _ (mem_image_of_mem g (mem_filter.2 ⟨hy, hfix⟩))
  have hcard : (t ∪ t.image g).card = t.card + u.card := by
    rw [hunion, card_union_of_disjoint hdis,
      card_image_of_injOn (hinj.mono (coe_subset.2 (filter_subset _ _)))]
  have hfix : Fintype.card (Function.fixedPoints (facePerm g (t ∪ t.image g) hb)) =
      t.card - u.card := by
    have h₁ : (t.filter fun x => g x = x).card + u.card = t.card :=
      card_filter_add_card_filter_not _
    rw [← h₁, Nat.add_sub_cancel, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x => ⟨x.1.1, ?_⟩
        invFun := fun x => ⟨⟨x.1, mem_union_left _ (mem_filter.1 x.2).1⟩,
          Subtype.ext (mem_filter.1 x.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hx : g x.1.1 = x.1.1 := congrArg Subtype.val x.2
    refine mem_filter.2 ⟨?_, hx⟩
    rcases mem_union.1 x.1.2 with hx' | hx'
    · exact hx'
    · obtain ⟨y, hy, hyx⟩ := mem_image.1 hx'
      rw [← hyx, (h y hy).1] at hx
      rwa [← hyx, ← hx]
  have hle : u.card ≤ t.card := card_le_card (filter_subset _ _)
  have hsq : facePerm g (t ∪ t.image g) hb ^ 2 = 1 :=
    Equiv.ext fun x => Subtype.ext (hgg x.1 x.2)
  rw [faceSign_eq_sign hb, Equiv.Perm.sign_of_pow_two_eq_one hsq, hfix, Fintype.card_coe, hcard,
    show (t.card + u.card - (t.card - u.card)) / 2 = u.card by omega]
  push_cast
  rw [← pow_add, show t.card + u.card + 1 + u.card = t.card + 1 + 2 * u.card by ring, pow_add,
    pow_mul, neg_one_sq, one_pow, mul_one]

end Antitone

/-- **The invariant chains of an order-reversing map.** For an order-reversing map `g` of a finite
poset the sum `∑ (-1)^{dim σ} ε(σ)` over the chains with `g(σ) = σ` is the Euler characteristic of
the order complex of the elements `x` with `x = g(g(x)) ≤ g(x)`. -/
theorem finsum_faceSign_eq_eulerChar_lowerTwoCycles [Finite P] {g : P → P} (hg : Antitone g) :
    ∑ᶠ s ∈ (orderComplex P).toPreAbstractSimplicialComplex.faces,
      (-1) ^ (s.card + 1) * faceSign g s =
        (fullSub (orderComplex P).toPreAbstractSimplicialComplex (lowerTwoCycles g)).eulerChar := by
  classical
  have hfin : (orderComplex P).toPreAbstractSimplicialComplex.faces.Finite := Set.toFinite _
  have hfix : (fullSub (orderComplex P).toPreAbstractSimplicialComplex
      (lowerTwoCycles g)).faces.Finite := Set.toFinite _
  rw [eulerChar_eq_sum_toFinset hfix, finsum_mem_eq_finite_toFinset_sum _ hfin,
    ← sum_filter_of_ne (p := fun s => s.image g = s) fun s _ hs => ?_]
  · symm
    refine sum_bij' (fun t _ => t ∪ t.image g) (fun s _ => s.filter (· ∈ lowerTwoCycles g))
      (fun t ht => ?_) (fun s hs => ?_) (fun t ht => ?_) (fun s hs => ?_) fun t ht => ?_
    · obtain ⟨hne, hch, hS⟩ := mem_fullSub_orderComplex.1 (hfix.mem_toFinset.1 ht)
      exact mem_filter.2 ⟨hfin.mem_toFinset.2 (mem_orderComplex_iff'.2
        ⟨hne.mono subset_union_left, union_image_isChain hg hch hS⟩), image_union_image hS⟩
    · obtain ⟨hs, hgs⟩ := mem_filter.1 hs
      obtain ⟨hne, hch⟩ := mem_orderComplex_iff'.1 (hfin.mem_toFinset.1 hs)
      refine hfix.mem_toFinset.2 (mem_fullSub_orderComplex.2 ⟨?_, fun p hp q hq =>
        hch p (mem_filter.1 hp).1 q (mem_filter.1 hq).1, fun p hp => (mem_filter.1 hp).2⟩)
      by_contra hempty
      have h := filter_union_image hg hch hgs
      rw [not_nonempty_iff_eq_empty.1 hempty, image_empty, union_empty] at h
      exact hne.ne_empty h.symm
    · exact filter_union_image_eq (mem_fullSub_orderComplex.1 (hfix.mem_toFinset.1 ht)).2.2
    · obtain ⟨hs, hgs⟩ := mem_filter.1 hs
      exact filter_union_image hg (mem_orderComplex_iff'.1 (hfin.mem_toFinset.1 hs)).2 hgs
    · exact (neg_one_pow_mul_faceSign
        (mem_fullSub_orderComplex.1 (hfix.mem_toFinset.1 ht)).2.2).symm
  · by_contra h
    exact hs (by rw [faceSign_of_image_ne h, mul_zero])

variable [Finite P]

/-- **Order-reversing maps of acyclic posets** (Björner, *Topological methods*, Section 3). Let `P`
be a finite poset whose order complex has vanishing reduced homology over a field of characteristic
zero, and let `g : P → P` be order-reversing. The order complex of the poset of the elements `x`
with `x = g(g(x)) ≤ g(x)` has reduced Euler characteristic `0`. -/
theorem reducedEulerChar_lowerTwoCycles_of_antitone
    (h : ∀ m, IsAcyclicBelow k (orderComplex P).toPreAbstractSimplicialComplex m) {g : P → P}
    (hg : Antitone g) : (orderComplex (lowerTwoCycles g)).reducedEulerChar = 0 := by
  classical
  rw [← reducedEulerChar_fullSub_orderComplex, PreAbstractSimplicialComplex.reducedEulerChar_def,
    ← finsum_faceSign_eq_eulerChar_lowerTwoCycles hg, sub_eq_zero]
  exact finsum_faceSign_eq_one_of_isAcyclicBelow k (Set.toFinite _) h
    (image_mem_orderComplex (.inr hg))

/-- **The Möbius number for an order-reversing map** (Björner, *Topological methods*, Section 3).
Let `g` be an order-reversing map of a finite poset that is acyclic over a field of characteristic
zero. The poset of the elements `x` with `x = g(g(x)) ≤ g(x)`, with an additional least element `0`
and greatest element `1`, satisfies `μ(0, 1) = 0`. -/
theorem mu_lowerTwoCycles_of_antitone
    (h : ∀ m, IsAcyclicBelow k (orderComplex P).toPreAbstractSimplicialComplex m) {g : P → P}
    (hg : Antitone g) (R : Type*) [Ring R]
    [LocallyFiniteOrder (WithBot (WithTop (lowerTwoCycles g)))]
    [DecidableEq (WithBot (WithTop (lowerTwoCycles g)))] :
    IncidenceAlgebra.mu R (⊥ : WithBot (WithTop (lowerTwoCycles g))) ⊤ = 0 := by
  rw [mu_withBot_withTop_eq_reducedEulerChar, reducedEulerChar_lowerTwoCycles_of_antitone h hg,
    Int.cast_zero]

/-- **Fixed points of order-reversing maps** (Björner, *Topological methods*, Section 3). Let `g` be
an order-reversing map of a finite poset that is acyclic over a field of characteristic zero. If
there is no `x` with `x = g(g(x)) < g(x)`, then `g` has exactly one fixed point. -/
theorem existsUnique_apply_eq_of_antitone
    (h : ∀ m, IsAcyclicBelow k (orderComplex P).toPreAbstractSimplicialComplex m) {g : P → P}
    (hg : Antitone g) (hlt : ∀ x, g (g x) = x → ¬ x < g x) : ∃! p, g p = p := by
  classical
  have hS : ∀ x ∈ lowerTwoCycles g, g x = x := fun x hx =>
    (eq_of_le_of_not_lt hx.2 (hlt x hx.1)).symm
  have hanti : ∀ x ∈ lowerTwoCycles g, ∀ y ∈ lowerTwoCycles g, x ≤ y → x = y := fun x hx y hy hxy =>
    le_antisymm hxy (by simpa only [hS x hx, hS y hy] using hg hxy)
  have hfix : (fullSub (orderComplex P).toPreAbstractSimplicialComplex
      (lowerTwoCycles g)).faces.Finite := Set.toFinite _
  have h₁ := reducedEulerChar_lowerTwoCycles_of_antitone h hg
  rw [← reducedEulerChar_fullSub_orderComplex, PreAbstractSimplicialComplex.reducedEulerChar_def,
    sub_eq_zero, eulerChar_eq_sum_toFinset hfix] at h₁
  -- the chains are the sets with one element
  have hcard : ∀ s ∈ hfix.toFinset, s.card = 1 := fun s hs => by
    obtain ⟨hne, hch, hs'⟩ := mem_fullSub_orderComplex.1 (hfix.mem_toFinset.1 hs)
    refine le_antisymm (card_le_one.2 fun a ha b hb => ?_) hne.card_pos
    exact (hch a ha b hb).elim (hanti a (hs' a ha) b (hs' b hb)) fun h =>
      (hanti b (hs' b hb) a (hs' a ha) h).symm
  rw [sum_congr rfl (g := fun _ => (1 : ℤ)) fun s hs => by rw [hcard s hs]; norm_num, sum_const,
    nsmul_one, Nat.cast_eq_one, card_eq_one] at h₁
  obtain ⟨s, hs⟩ := h₁
  have hmem : ∀ p, g p = p → ({p} : Finset P) = s := fun p hp =>
    mem_singleton.1 (hs ▸ hfix.mem_toFinset.2 (mem_fullSub_orderComplex.2
      ⟨singleton_nonempty p, by simp, fun q hq => by
        rw [mem_singleton.1 hq]
        exact ⟨by rw [hp, hp], hp.ge⟩⟩))
  have hs' := hfix.mem_toFinset.1 (hs ▸ mem_singleton_self s)
  obtain ⟨⟨p, hp⟩, -, hps⟩ := mem_fullSub_orderComplex.1 hs'
  exact ⟨p, hS p (hps p hp), fun q hq => singleton_injective
    ((hmem q hq).trans (hmem p (hS p (hps p hp))).symm)⟩

end Poset

end TopComb
