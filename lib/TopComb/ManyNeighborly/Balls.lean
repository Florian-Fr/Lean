module

public import TopComb.ManyNeighborly.Counting
public import TopComb.Combinatorics.Pseudomanifold.Subdivision

/-!
# Balls inside the cyclic sphere

The antistar of the last vertex in a switched sphere is a PL ball in the
cyclic sphere on the remaining labels. Newman's theorem supplies the
complementary ball. The small faces are in their common boundary.
-/

@[expose] public section

noncomputable section

open Finset PreAbstractSimplicialComplex PaperLib.PreAbstractSimplicialComplex

namespace TopComb.ManyNeighborly

variable {n k w : ℕ} {E I : Finset (Finset ℕ)}
  {K : PreAbstractSimplicialComplex ℕ} {T : Finset ℕ}

private theorem circle_top (hk : 2 ≤ k) (hn : 4*k ≤ n)
    (hr : T ⊆ range (n+1)) (hc : T.card = 2*k) (ht : Pattern n k I T) :
    T ∈ circle (n-1) k := by
  have hn' : 2*k ≤ n-1 := by omega
  rw [circle_iff (by omega) hn' (by rwa [show n-1+2 = n+1 by omega]) (by omega)]
  refine ⟨card_pos.mp (by omega),?_⟩
  intro Y hy hs h0
  rcases ht with ⟨Z,hz,_,_,rfl⟩ | ⟨X,hx,_,rfl⟩ | ⟨X,hx,_,rfl⟩
  · rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at h0
    have small (v : ℕ) (hv : Y.erase v ⊆ tile Z) : Y.card ≤ k := by
      have hh : Spaced (Y.erase v) :=
        fun _ hi hi' => hs _ (mem_of_mem_erase hi) (mem_of_mem_erase hi')
      have := hh.card_le hv
      have := card_le_card (show Y ⊆ insert v (Y.erase v) by
        intro i hi
        by_cases he : i = v
        · exact mem_insert.mpr (.inl he)
        exact mem_insert.mpr (.inr (mem_erase.mpr ⟨he,hi⟩)))
      rw [card_insert_of_notMem (notMem_erase _ _)] at this
      omega
    by_cases he : 0 ∈ Y
    · apply small 0
      intro i hi
      obtain ⟨hni,him⟩ := mem_erase.mp hi
      exact (mem_insert.mp ((mem_insert.mp (hy him)).resolve_left hni)).resolve_left
        (ne_of_mem_of_not_mem him (h0 he))
    apply small n
    intro i hi
    obtain ⟨hnn,him⟩ := mem_erase.mp hi
    exact (mem_insert.mp ((mem_insert.mp (hy him)).resolve_left
      (ne_of_mem_of_not_mem him he))).resolve_left hnn
  · exact (hs.card_le hy).trans_eq (card_up.trans hx.card)
  · exact (hs.card_le hy).trans_eq hx.card

theorem Stage.antistar (h : Stage n k I K) (hk : 2 ≤ k) (hn : 4*k ≤ n) :
    (deletion K {n+1}).IsCombinatorialBall (2*k-1) ∧
    (deletion K {n+1}).pseudomanifoldBoundary (2*k-1) = link K {n+1} ∧
    deletion K {n+1} ≤ circle (n-1) k := by
  have hv : {n+1} ∈ K := h.neighbor _ (singleton_subset_iff.mpr (mem_range.mpr (by omega)))
    (singleton_nonempty _) (by simp; omega)
  have he : 2*k-1 = 2*k-2+1 := by omega
  have hs := h.sphere
  rw [he] at hs
  have hb := Pseudomanifold.IsCombinatorialSphere.isCombinatorialBall_deletion hs hv
  rw [he]
  refine ⟨hb,Pseudomanifold.IsCombinatorialSphere.pseudomanifoldBoundary_deletion hs hv,?_⟩
  intro T ht
  obtain ⟨U,hu,htu,hc⟩ := hb.isPure.exists_coface ht
  rw [mem_deletion,singleton_subset_iff] at hu
  obtain ⟨hm,hp⟩ := hu
  have hr : U ⊆ range (n+1) := by
    intro i hi
    have := mem_range.mp (h.ground _ hm hi)
    have := ne_of_mem_of_not_mem hi hp
    exact mem_range.mpr (by omega)
  have hx : U.card = 2*k := by omega
  exact StellarMoves.mem_of_subset (circle_top hk hn hr hx ((h.away U hx hp).mp hm))
    htu (StellarMoves.nonempty_of_mem ht)

/-- The complementary ball on the first `n+1` labels. -/
def part (K : PreAbstractSimplicialComplex ℕ) (n k : ℕ) :=
  sdiffFacets (circle (n-1) k) (deletion K {n+1}) (2*k-1)

/-- A `(k-1)`-neighborly, `(k-1)`-stacked PL ball contained in
the cyclic sphere with `N` vertices. -/
structure Ball (k N : ℕ) (B : PreAbstractSimplicialComplex ℕ) : Prop where
  ball : B.IsCombinatorialBall (2*k-1)
  sub : B ≤ circle (N-2) k
  neighbor : ∀ T : Finset ℕ, T ⊆ range N → T.Nonempty → T.card ≤ k-1 → T ∈ B
  stacked : ∀ T ∈ B, T.card ≤ k → T ∈ B.pseudomanifoldBoundary (2*k-1)

theorem Stage.ball (h : Stage n k I K) (hk : 2 ≤ k) (hn : 4*k ≤ n) :
    Ball k (n+1) (part K n k) ∧
    (part K n k).pseudomanifoldBoundary (2*k-1) = link K {n+1} := by
  obtain ⟨hb,he,hsub⟩ := h.antistar hk hn
  have hs := circle_sphere (show 0 < k by omega) (show 2*k ≤ n-1 by omega)
  have hd : 1 ≤ 2*k-1 := by omega
  have hw : (part K n k).pseudomanifoldBoundary (2*k-1) = link K {n+1} :=
    (pseudomanifoldBoundary_eraseFacets hd hs.sphere hsub).trans he
  have h₂ : part K n k ≤ circle (n-1) k := sdiffFacets_le _ _ _
  refine ⟨⟨hs.sphere.isCombinatorialBall_eraseFacets hd hb hsub,?_,?_,?_⟩,hw⟩
  · rwa [show n+1-2 = n-1 by omega]
  · intro T ht he hc
    have hh := (h.toSphere.apex_link hk).neighbor T ht he hc
    rw [← hw] at hh
    exact pseudomanifoldBoundary_le _ _ hh
  · intro T ht hc
    have hr := hs.ground T (h₂ ht)
    rw [show n-1+2 = n+1 by omega] at hr
    rw [hw, ← he, ← inf_eraseFacets_eq_pseudomanifoldBoundary hd hs.sphere
      hb.isCombinatorialManifold hsub]
    rw [PreAbstractSimplicialComplex.mem_inf,mem_deletion,singleton_subset_iff]
    exact ⟨ht,h.neighbor _ (hr.trans (range_mono (by omega))) (StellarMoves.nonempty_of_mem ht) hc,
      fun ha => Nat.lt_irrefl _ (mem_range.mp (hr ha))⟩


/-- **Theorem 4.2 of arXiv:2104.04476.** The balls inside the cyclic
sphere can also be distinguished by their boundary complexes. -/
theorem many_balls {N : ℕ} (hk : 2 ≤ k) (hN : 4*k+1 ≤ N) :
    ∃ S : Finset (PreAbstractSimplicialComplex ℕ), (∀ B ∈ S, Ball k N B) ∧
      Set.InjOn (fun B : PreAbstractSimplicialComplex ℕ => B.pseudomanifoldBoundary (2*k-1)) ↑S ∧
      2 ^ (N ^ (k-1) / cost k) ≤ S.card := by
  classical
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hn : 4*k ≤ n := by omega
  obtain ⟨w,E,hE,hc⟩ := many_switches hk hn
  choose f hf hr using fun D : ↥(E.powerset) => hE.encode_stage hk (by omega)
    (mem_powerset.mp D.property)
  have hb (D) := (hf D).choose_spec.ball hk hn
  let g := fun D => part (f D) n k
  have hj (D D') (he : (g D).pseudomanifoldBoundary (2*k-1) =
      (g D').pseudomanifoldBoundary (2*k-1)) : D = D' := by
    have hl : link (f D) {n+1} = link (f D') {n+1} :=
      (hb D).2.symm.trans (he.trans (hb D').2)
    apply Subtype.ext
    ext Y
    by_cases hy : Y ∈ E
    · rw [← hr D Y hy, ← hr D' Y hy, ← (hE Y hy).1.read_link hk, ← (hE Y hy).1.read_link hk,hl]
    exact iff_of_false (fun h => hy (mem_powerset.mp D.property h))
      (fun h => hy (mem_powerset.mp D'.property h))
  have hgi : Function.Injective g :=
    fun D D' he => hj D D'
      (congrArg (fun B : PreAbstractSimplicialComplex ℕ => B.pseudomanifoldBoundary (2*k-1)) he)
  refine ⟨univ.image g,?_,?_,?_⟩
  · intro B hB
    obtain ⟨D,_,rfl⟩ := mem_image.mp hB
    exact (hb D).1
  · intro B hB B' hB' he
    obtain ⟨D,_,rfl⟩ := mem_image.mp hB
    obtain ⟨D',_,rfl⟩ := mem_image.mp hB'
    exact congrArg g (hj D D' he)
  · rw [card_image_of_injective _ hgi,card_univ,Fintype.card_coe,card_powerset]
    exact Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.div_le_of_le_mul ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans hc))

end TopComb.ManyNeighborly
