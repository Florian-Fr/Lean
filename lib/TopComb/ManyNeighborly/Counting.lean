module

public import TopComb.ManyNeighborly.Levels
public import TopComb.ManyNeighborly.Sweep

/-!
# Counting labeled spheres

At a common weight, every subset of switches gives a distinct sphere, and
each choice can also be recovered from the link of the last vertex. This
yields the odd and even cases of Theorem 1.2 of arXiv:2104.04476.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb.ManyNeighborly

variable {d n k w N : ℕ} {E D : Finset (Finset ℕ)}
  {K : PreAbstractSimplicialComplex ℕ}

/-- All choices of a common weight level are realized. -/
theorem AtWeight.encode_stage (h : AtWeight n k w E) (hk : 2 ≤ k) (hn : 2*k ≤ n) (hd : D ⊆ E) :
    ∃ K : PreAbstractSimplicialComplex ℕ, (∃ I, Stage n k I K) ∧
      ∀ Y ∈ E, mark n Y ∈ K ↔ Y ∈ D := by
  classical
  let I := D ∪ (range n).powerset.filter (fun Y => Tag n k Y ∧ weight Y < w)
  have hi : ∀ Y ∈ I, Tag n k Y ∧ weight Y ≤ w := by
    intro Y hy
    rcases mem_union.mp hy with hy|hy
    · exact ⟨(h Y (hd hy)).1,(h Y (hd hy)).2.le⟩
    · exact ⟨(mem_filter.mp hy).2.1,(mem_filter.mp hy).2.2.le⟩
  have hl (Y) (hy : Tag n k Y) (hny : Y ∉ I) : w ≤ weight Y := by
    by_contra! hh
    apply hny
    refine mem_union.mpr (.inr (mem_filter.mpr ⟨mem_powerset.mpr ?_,hy,hh⟩))
    intro i hi
    exact mem_range.mpr (by have := hy.lt i hi; omega)
  obtain ⟨K,hs⟩ := sweep (I := I) hk hn (fun Y hy => (hi Y hy).1)
    (fun Z hz Y hy hny => (hi Z hz).2.trans (hl Y hy hny))
  refine ⟨K,⟨I,hs⟩,fun Y hy => ?_⟩
  obtain ⟨ht,he⟩ := h Y hy
  rw [hs.detect Y ht (fun Z hz => (hi Z hz).2.trans he.ge)]
  exact ⟨fun hm => (mem_union.mp hm).resolve_right
    (fun hh => he.not_lt (mem_filter.mp hh).2.2),fun hm => mem_union_left _ hm⟩

theorem AtWeight.encode (h : AtWeight n k w E) (hk : 2 ≤ k) (hn : 2*k ≤ n) (hd : D ⊆ E) :
    ∃ K : PreAbstractSimplicialComplex ℕ, Sphere (2*k) k (n+2) K ∧
      ∀ Y ∈ E, mark n Y ∈ K ↔ Y ∈ D := by
  obtain ⟨K,⟨I,hs⟩,hm⟩ := h.encode_stage hk hn hd
  exact ⟨K,hs.toSphere,hm⟩

/-- Link of the distinguished vertex, with one less label. -/
theorem Sphere.apex_link (h : Sphere (2*k) k (n+2) K) (hk : 2 ≤ k) :
    Sphere (2*k-1) (k-1) (n+1) (link K {n+1}) := by
  have hv : {n+1} ∈ K := h.neighbor _ (singleton_subset_iff.mpr (mem_range.mpr (by omega)))
    (singleton_nonempty _) (by simp; omega)
  refine ⟨by simpa using h.sphere.isCombinatorialSphere_link hv (by simp; omega),?_,?_⟩
  · intro T ht i hi
    obtain ⟨hm,hs,_⟩ := mem_link.mp ht
    have hlt := mem_range.mp (h.ground T hm hi)
    have hne := ne_of_mem_of_not_mem hi (disjoint_singleton_right.mp hs)
    exact mem_range.mpr (by omega)
  · intro T hs hne hc
    have hp : n+1 ∉ T := fun ht => (Nat.lt_irrefl _ (mem_range.mp (hs ht)))
    have hr := hs.trans (range_mono (Nat.le_succ _))
    refine mem_link.mpr ⟨h.neighbor _ hr hne (by omega),
      disjoint_singleton_right.mpr hp,?_⟩
    rw [union_comm,singleton_union]
    exact h.neighbor _ (insert_subset (mem_range.mpr (by omega)) hr)
      (insert_nonempty _ _) (by rw [card_insert_of_notMem hp]; omega)

theorem Tag.read_link {Y : Finset ℕ} (hy : Tag n k Y) (hk : 2 ≤ k) :
    up (up Y) ∈ link K {n+1} ↔ mark n Y ∈ K := by
  rw [mem_link,union_comm,singleton_union,mark]
  refine ⟨fun h => h.2.2, fun hm => ⟨?_,disjoint_singleton_right.mpr hy.no_right,hm⟩⟩
  exact StellarMoves.mem_of_subset hm (subset_insert _ _) ((hy.pos hk).image Nat.succ)

/-- All spheres in a finite set have the specified dimension,
number of vertices and maximal neighborliness. -/
def Family (d N : ℕ) (S : Finset (PreAbstractSimplicialComplex ℕ)) : Prop :=
  ∀ K ∈ S, Sphere d (d / 2) N K

/-- A single large level supplies labeled spheres in two consecutive dimensions. -/
theorem AtWeight.families (h : AtWeight n k w E) (hk : 2 ≤ k) (hn : 2*k ≤ n) :
    (∃ S, Family (2*k) (n+2) S ∧ S.card = 2 ^ E.card) ∧
    (∃ S, Family (2*k-1) (n+1) S ∧ S.card = 2 ^ E.card) := by
  classical
  choose f hf hr using fun D : ↥(E.powerset) => h.encode hk hn (mem_powerset.mp D.property)
  let g := fun D => link (f D) {n+1}
  have inj : Function.Injective g := by
    intro D D' he
    apply Subtype.ext
    ext Y
    by_cases hy : Y ∈ E
    · rw [← hr D Y hy, ← hr D' Y hy, ← (h Y hy).1.read_link hk,
        ← (h Y hy).1.read_link hk]
      exact iff_of_eq (congrArg (up (up Y) ∈ ·) he)
    have hm : Y ∉ D.val := fun he => hy (mem_powerset.mp D.property he)
    have hm' : Y ∉ D'.val := fun he => hy (mem_powerset.mp D'.property he)
    exact iff_of_false hm hm'
  have inj' : Function.Injective f :=
    fun _ _ he => inj (congrArg (fun K => link K {n+1}) he)
  have hc : (univ : Finset ↥(E.powerset)).card = 2 ^ E.card := by simp
  constructor
  · refine ⟨univ.image f,?_,(card_image_of_injective _ inj').trans hc⟩
    intro K hK
    obtain ⟨D,_,rfl⟩ := mem_image.mp hK
    rw [show 2*k / 2 = k by omega]
    exact hf D
  · refine ⟨univ.image g,?_,(card_image_of_injective _ inj).trans hc⟩
    intro K hK
    obtain ⟨D,_,rfl⟩ := mem_image.mp hK
    rw [show (2*k-1) / 2 = k-1 by omega]
    exact (hf D).apex_link hk

/-- The coefficient denominator for labeled spheres in dimension `d-1`. -/
def denominator (d : ℕ) := cost ((d+1)/2)

/-- **Theorem 1.2 of arXiv:2104.04476.** For each `d ≥ 5` and every sufficiently
large `N`, there are at least `2^(N^⌊(d−1)/2⌋ / C)` different labeled
neighborly PL spheres, with natural division and `C = denominator d`. -/
theorem labeled (hd : 5 ≤ d) (hn : 2*d+4 ≤ N) :
    ∃ S, Family d N S ∧ 2 ^ (N ^ ((d-1)/2) / denominator d) ≤ S.card := by
  let k := (d+1)/2
  have hk : 2 ≤ k := by unfold k; omega
  have he : (d-1)/2 = k-1 := by unfold k; omega
  have split : d = 2*k ∨ d = 2*k-1 := by unfold k; omega
  have go (t : ℕ) (ht : 4*k ≤ t) (hN : N ≤ t+2)
      (u : d = 2*k ∧ N = t+2 ∨ d = 2*k-1 ∧ N = t+1) :
      ∃ S, Family d N S ∧ 2 ^ (N ^ ((d-1)/2) / denominator d) ≤ S.card := by
    obtain ⟨w,E,hE,hc⟩ := many_switches hk ht
    obtain ⟨h₁,h₂⟩ := hE.families hk (by omega)
    have hm : N ^ ((d-1)/2) / denominator d ≤ E.card := by
      rw [he]
      exact Nat.div_le_of_le_mul ((Nat.pow_le_pow_left hN _).trans hc)
    obtain ⟨S,hS,hSc⟩ : ∃ S, Family d N S ∧ S.card = 2 ^ E.card := by
      rcases u with ⟨e,f⟩|⟨e,f⟩
      · rw [e,f]
        exact h₁
      · rw [e,f]
        exact h₂
    exact ⟨S,hS,hSc.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hm⟩
  rcases split with he|he
  · exact go (N-2) (by omega) (by omega) (.inl ⟨he, by omega⟩)
  · exact go (N-1) (by omega) (by omega) (.inr ⟨he, by omega⟩)

end TopComb.ManyNeighborly
