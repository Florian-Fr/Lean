module

public import TopComb.CrossIndexG.Unions
public import TopComb.CrossIndexG.SimplicialComparison

/-!
# Unions of subcomplexes and the simplicial index

arXiv:2605.12909 (V. Bui, H. R. Daneshpajouh, R. Karasev, *The mapping index through the lens of
the cross-index*), Theorem 1.3 and Corollary 2.6.

* `succ_xind_face_union_le`, `xind_face_union_le` (**Theorem 1.3**): for a simplicial `G`-complex
  `X = K ∪ L` with `G`-invariant subcomplexes `K, L`,
  `xind F(X) ≤ xind F(K) + xind F(L) + 1`. The faces of `K` form a downward-closed `G`-invariant
  subposet of `F(X)` isomorphic to `F(K)`, so Lemma 3.11 applies. Freeness is not needed.
* `xind_le_of_sind_le` (**Corollary 2.6**): a simplicial `G`-map `Δ P → E_n G` splits `P` into the
  `G`-invariant parts `A_0, …, A_n` (the preimages of the join factors) of cross-index `0`
  (Proposition 2.4); adding them one at a time with Theorem 1.4 gives `xind P ≤ 2 n`, and
  `xind P ≤ n` for a group of order two.
* `xind_eq_sind_of_card_two` (**Corollary 2.6 (a)**): `xind P = sind Δ P` for `G = ℤ/2`.
* `sind_bounds` (**Corollary 2.6 (b)**): `⌈xind P / 2⌉ ≤ sind Δ P ≤ xind P` (for every group), and
  `sind_eq_top_iff`: `sind Δ P = ⊤ ↔ xind P = ⊤`.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TauCeti.SetLike

namespace TopComb.CrossIndexG

attribute [local instance] faceMulActionPre covariantClass_face

/-! ### Theorem 1.3 -/

section Face

variable {G : Type*} [Group G] {V : Type*} [MulAction G V] {X K L : AbstractSimplicialComplex V}
  [X.IsSimplicialAction G] [K.IsSimplicialAction G]

/-- The faces of a subcomplex `K` of `X`, a `G`-invariant subposet of `F(X)`. -/
def faceSub (X K : AbstractSimplicialComplex V) [X.IsSimplicialAction G]
    [K.IsSimplicialAction G] : SubMulAction G (Face X.toPreAbstractSimplicialComplex) where
  carrier := {σ | σ.1 ∈ K}
  smul_mem' g _ h := IsSimplicialAction.smul_mem g h

/-- The faces of `K` inside `F(X)` form a copy of `F(K)`. -/
theorem xind_faceSub (hK : ∀ σ ∈ K, σ ∈ X) :
    xind G (faceSub (G := G) X K) = xind G (Face K.toPreAbstractSimplicialComplex) :=
  xind_eq_of_maps
    ⟨⟨fun σ => ⟨σ.1.1, σ.2⟩, fun _ _ h => h⟩, fun _ _ => rfl⟩
    ⟨⟨fun τ => ⟨⟨τ.1, hK _ τ.2⟩, τ.2⟩, fun _ _ h => h⟩, fun _ _ => rfl⟩

/-- The faces of a subcomplex form a downward-closed subposet of `F(X)`. -/
theorem mem_faceSub_of_le {σ τ : Face X.toPreAbstractSimplicialComplex}
    (hτ : τ ∈ faceSub (G := G) X K) (h : σ ≤ τ) : σ ∈ faceSub (G := G) X K :=
  (K.isRelLowerSet_faces (show τ.1 ∈ K from hτ)).2 h (X.isRelLowerSet_faces σ.2).1

variable [L.IsSimplicialAction G]

/-- **Theorem 1.3** of arXiv:2605.12909 (shifted form): for a simplicial `G`-complex `X = K ∪ L`
with `G`-invariant subcomplexes `K, L`,
`xind F(X) + 1 ≤ (xind F(K) + 1) + (xind F(L) + 1)`. -/
theorem succ_xind_face_union_le (hK : ∀ σ ∈ K, σ ∈ X) (hL : ∀ σ ∈ L, σ ∈ X)
    (hX : ∀ σ ∈ X, σ ∈ K ∨ σ ∈ L) :
    WithBot.succ (xind G (Face X.toPreAbstractSimplicialComplex)) ≤
      WithBot.succ (xind G (Face K.toPreAbstractSimplicialComplex)) +
        WithBot.succ (xind G (Face L.toPreAbstractSimplicialComplex)) := by
  rw [← xind_faceSub hK, ← xind_faceSub hL]
  exact succ_xind_le_of_downClosed (fun σ => hX σ.1 σ.2) fun _ _ hτ h => mem_faceSub_of_le hτ h

/-- **Theorem 1.3** of arXiv:2605.12909: for a simplicial `G`-complex `X = K ∪ L` with nonempty
`G`-invariant subcomplexes `K, L`, `xind F(X) ≤ xind F(K) + xind F(L) + 1`. -/
theorem xind_face_union_le [Nonempty (Face K.toPreAbstractSimplicialComplex)]
    [Nonempty (Face L.toPreAbstractSimplicialComplex)]
    (hK : ∀ σ ∈ K, σ ∈ X) (hL : ∀ σ ∈ L, σ ∈ X) (hX : ∀ σ ∈ X, σ ∈ K ∨ σ ∈ L) :
    xind G (Face X.toPreAbstractSimplicialComplex) ≤
      xind G (Face K.toPreAbstractSimplicialComplex) +
        xind G (Face L.toPreAbstractSimplicialComplex) + 1 := by
  have := le_add_mul_of_withBotSucc_le (k := 1) xind_ne_bot xind_ne_bot
    (by simpa using succ_xind_face_union_le (G := G) hK hL hX)
  simpa [add_assoc] using this

end Face

/-! ### Corollary 2.6 -/

section Partition

variable {G : Type*} [Group G] {P : Type*} [Preorder P] [MulAction G P]

/-- The elements of level at most `k`. -/
def levelLESub (lev : P → ℕ) (hlev : ∀ (g : G) x, lev (g • x) = lev x) (k : ℕ) :
    SubMulAction G P where
  carrier := {x | lev x ≤ k}
  smul_mem' g x h := show lev (g • x) ≤ k by rw [hlev]; exact h

/-- The elements of level `k`. -/
def levelEqSub (lev : P → ℕ) (hlev : ∀ (g : G) x, lev (g • x) = lev x) (k : ℕ) :
    SubMulAction G P where
  carrier := {x | lev x = k}
  smul_mem' g x h := show lev (g • x) = k by rw [hlev]; exact h

/-- **Adding the parts of a partition one at a time** (Corollary 2.6): if `P` is split by an
invariant `lev : P → {0, …, n}` into parts on which an equivariant sign `s` is constant on
comparable pairs (parts of cross-index `0`), and adding a part of cross-index `0` costs at most
`c`, then `P` maps to `Q_{c n} G`. -/
theorem exists_isXMap_of_partition (c : ℕ)
    (step : ∀ (A' B' : SubMulAction G P) (sA' sB' : P → G) (vA' vB' : P → ℕ) (k : ℕ),
      IsXMap (A' : Set P) sA' vA' k → IsXMap (B' : Set P) sB' vB' 0 →
        ∃ (s : P → G) (v : P → ℕ), IsXMap ((A' : Set P) ∪ B') s v (k + c))
    (lev : P → ℕ) (s : P → G) (hlev : ∀ (g : G) x, lev (g • x) = lev x)
    (hs : ∀ (g : G) x, s (g • x) = g * s x) (hc : ∀ x y, x ≤ y → lev x = lev y → s x = s y)
    {n : ℕ} (hn : ∀ x, lev x ≤ n) :
    ∃ (s' : P → G) (v' : P → ℕ), IsXMap (Set.univ : Set P) s' v' (c * n) := by
  have hpart : ∀ k, IsXMap (levelEqSub lev hlev k : Set P) s (fun _ => 0) 0 := fun k =>
    ⟨fun g x _ => hs g x, fun _ _ _ => rfl, fun _ _ => le_rfl,
      fun x hx y hy hxy => .inl ⟨hc x y hxy (hx.trans hy.symm), rfl⟩⟩
  have key : ∀ k, ∃ (s' : P → G) (v' : P → ℕ),
      IsXMap (levelLESub lev hlev k : Set P) s' v' (c * k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨s, fun _ => 0, (hpart 0).subset fun x hx => ?_⟩
      exact Nat.le_zero.mp hx
    | succ k ih =>
      obtain ⟨s', v', h⟩ := ih
      obtain ⟨s'', v'', h'⟩ := step _ (levelEqSub lev hlev (k + 1)) _ _ _ _ _ h (hpart (k + 1))
      refine ⟨s'', v'', (h'.subset fun x hx => ?_).le (by rw [Nat.mul_succ])⟩
      rcases Nat.lt_or_eq_of_le (show lev x ≤ k + 1 from hx) with hlt | heq
      · exact .inl (Nat.lt_succ_iff.mp hlt)
      · exact .inr heq
  obtain ⟨s', v', h⟩ := key n
  exact ⟨s', v', h.subset fun x _ => hn x⟩

end Partition

section SInd

variable {G : Type} [Group G] {P : Type*} [Preorder P] [MulAction G P]
  [CovariantClass G P (· • ·) (· ≤ ·)]

omit [CovariantClass G P (· • ·) (· ≤ ·)] in
/-- A simplicial `G`-map `Δ P → E_n G` gives the partition of Proposition 2.4: the level and the
sign of its vertex map. -/
theorem exists_partition_of_mapsToE {n : ℕ} (h : MapsToE G (orderComplex P) n) :
    ∃ (lev : P → ℕ) (s : P → G), (∀ (g : G) x, lev (g • x) = lev x) ∧
      (∀ (g : G) x, s (g • x) = g * s x) ∧ (∀ x y, x ≤ y → lev x = lev y → s x = s y) ∧
      ∀ x, lev x ≤ n := by
  classical
  obtain ⟨f, hf, hs⟩ := h
  refine ⟨fun x => (f x).1, fun x => (f x).2, fun g x => ?_, fun g x => ?_, fun x y hxy hl => ?_,
    fun x => Nat.lt_succ_iff.mp (f x).1.isLt⟩
  · show ((f (g • x)).1 : ℕ) = (f x).1
    rw [hf]; rcases f x with ⟨i, b⟩; rfl
  · show (f (g • x)).2 = g * (f x).2
    rw [hf]; rcases f x with ⟨i, b⟩; rfl
  · have hmem : ({x, y} : Finset P) ∈ orderComplex P :=
      (pair_mem_orderComplex_iff x y).mpr (.inl hxy)
    exact congrArg Sigma.snd (hs _ hmem x (by simp) y (by simp) (Fin.ext hl))

/-- **Corollary 2.6**: `sind Δ P ≤ n` gives `xind P ≤ 2 n`, for every group `G`. -/
theorem xind_le_of_sind_le {n : ℕ} (h : sind G (orderComplex P) ≤ n) : xind G P ≤ (2 * n : ℕ) := by
  obtain ⟨lev, s, hlev, hs, hc, hn⟩ := exists_partition_of_mapsToE (sind_le_natCast_iff.mp h)
  obtain ⟨s', v', h'⟩ := exists_isXMap_of_partition 2
    (fun _ _ _ _ _ _ _ hA hB => ⟨_, _, isXMap_union_zero hA hB⟩) lev s hlev hs hc hn
  exact xind_le_iff_isXMap_univ.mpr ⟨s', v', h'⟩

/-- **Corollary 2.6** for a group of order two: `sind Δ P ≤ n` gives `xind P ≤ n`. -/
theorem xind_le_of_sind_le_of_card_two (hG : Nat.card G = 2) {n : ℕ}
    (h : sind G (orderComplex P) ≤ n) : xind G P ≤ n := by
  obtain ⟨t, ht⟩ := exists_mul_of_card_eq_two hG
  obtain ⟨lev, s, hlev, hs, hc, hn⟩ := exists_partition_of_mapsToE (sind_le_natCast_iff.mp h)
  obtain ⟨s', v', h'⟩ := exists_isXMap_of_partition 1
    (fun _ _ _ _ _ _ _ hA hB => ⟨_, _, isXMap_union_zero_of_order_two ht hA hB⟩) lev s hlev hs hc
    hn
  exact xind_le_iff_isXMap_univ.mpr ⟨s', v', h'.le (by omega)⟩

/-- **Corollary 2.6 (a)** of arXiv:2605.12909: for `G = ℤ/2` (any group of order two),
`xind P = sind Δ P`. -/
theorem xind_eq_sind_of_card_two (hG : Nat.card G = 2) : xind G P = sind G (orderComplex P) :=
  le_antisymm
    (le_of_forall_natCast_le (fun h => xind_eq_bot_iff.mpr (sind_eq_bot_iff.mp h))
      fun _ hn => xind_le_of_sind_le_of_card_two hG hn)
    sind_orderComplex_le_xind

/-- **Corollary 2.6 (b)** of arXiv:2605.12909: if `xind P = a` and `sind Δ P = s` are finite, then
`⌈a / 2⌉ ≤ s ≤ a`. This holds for every group `G`. -/
theorem sind_bounds {a s : ℕ} (ha : xind G P = a) (hs : sind G (orderComplex P) = s) :
    (a + 1) / 2 ≤ s ∧ s ≤ a := by
  have h1 := xind_le_of_sind_le (G := G) (P := P) hs.le
  have h2 := sind_orderComplex_le_xind (G := G) (P := P)
  rw [ha] at h1 h2
  rw [hs] at h2
  have h1' : a ≤ 2 * s := by exact_mod_cast h1
  have h2' : s ≤ a := by exact_mod_cast h2
  omega

/-- The simplicial index of `Δ P` is infinite exactly when the cross-index of `P` is. -/
theorem sind_eq_top_iff : sind G (orderComplex P) = ⊤ ↔ xind G P = ⊤ := by
  constructor
  · intro h
    exact top_le_iff.mp (h ▸ sind_orderComplex_le_xind)
  · intro h
    by_contra hne
    obtain ⟨n, hn⟩ : ∃ n : ℕ, sind G (orderComplex P) ≤ n := by
      induction hs : sind G (orderComplex P) using WithBot.recBotCoe with
      | bot => exact ⟨0, bot_le⟩
      | coe b =>
        induction b using ENat.recTopCoe with
        | top => exact absurd hs hne
        | coe b => exact ⟨b, le_rfl⟩
    have := xind_le_of_sind_le hn
    rw [h] at this
    have h' : (((2 * n : ℕ) : ℕ∞) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := top_le_iff.mp this
    exact ENat.natCast_ne_top (2 * n) (WithBot.coe_injective h')

end SInd

end TopComb.CrossIndexG
