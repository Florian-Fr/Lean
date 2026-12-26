module

public import TopComb.GromovHyperbolic.WeightedTrees
public import PaperLib.GroupTheory.GeometricGroupTheory.RoughlyGeodesic

/-!
# Approximation of finite subsets of hyperbolic spaces by trees

Let `S` be a set of `n ≥ 2` points of a `δ`-hyperbolic space (`Metric.IsGromovHyperbolicWith δ X`).
Then there is a tree with `2 n - 2` vertices and edge lengths, and a bijection of `S` with the set
of leaves of the tree, that changes the distances by at most `2 k δ`, for every `k` with
`n - 2 ≤ 2 ^ k` (`IsGromovHyperbolicWith.exists_isTreeDist`). The distances in the tree are the
smaller ones. Edges of length zero are allowed; without them a point between two others is not a
leaf.

For `n = 4` the constant is `2 δ`. For `δ = 0` the distances are the same
(`IsGromovHyperbolicWith.exists_isTreeDist_zero`). Since trees are `0`-hyperbolic, this
characterizes the finite `0`-hyperbolic spaces.

The proof has two parts. For a base point `o` replace the product `(x | y)_o` by the largest number
`t` such that `x` and `y` are connected by a chain of points of `S \\ {o}` in which consecutive
points have products at least `t`. The new products satisfy the ultrametric inequality exactly.
Second, such products are realized by a tree (`exists_isTreeDist_of_ultrametric`), by induction on
the number of points: remove one of the two points with the largest product.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Lemmas 8.4.10, 8.4.11 and
  8.4.15
* P. Buneman, *The recovery of trees from measures of dissimilarity*, 1971
-/

@[expose] public section

open Set Metric
open SimpleGraph hiding dist dist_self dist_comm

namespace TopComb.GromovHyperbolic

/-- **Realization of ultrametric products by a tree**: let `h x ≥ 0` be numbers for the points `x`
of a finite nonempty set `S`, and let `c x y` be symmetric with `0 ≤ c x y ≤ h x` and
`min (c x y) (c y z) ≤ c x z`. Then there is a tree with edge lengths and `2 |S|` vertices whose
leaves are a vertex `o` and vertices `φ x`, `x ∈ S`, such that `φ x` has distance `h x` from `o` and
distance `h x + h y - 2 c x y` from `φ y`. -/
theorem exists_isTreeDist_of_ultrametric {X : Type*} (n : ℕ) :
    ∀ (S : Finset X) (_ : S.card = n + 1) (h : X → ℝ) (c : X → X → ℝ) (_ : ∀ x ∈ S, 0 ≤ h x)
      (_ : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y = c y x ∧ 0 ≤ c x y ∧ c x y ≤ h x)
      (_ : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z → min (c x y) (c y z) ≤ c x z),
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (w : Sym2 V → ℝ) (L : V → V → ℝ) (o : V)
      (φ : X → V), IsTreeDist G w L ∧ Fintype.card V = 2 * (n + 1) ∧ InjOn φ S ∧
      (∀ x ∈ S, φ x ≠ o) ∧ (∀ v, IsLeaf G v ↔ v = o ∨ ∃ x ∈ S, φ x = v) ∧
      (∀ x ∈ S, L o (φ x) = h x) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → L (φ x) (φ y) = h x + h y - 2 * c x y := by
  classical
  induction n with
  | zero =>
    intro S hS h c h0 _ _
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hS
    -- One edge, attached to a point.
    have hT : IsTreeDist (⊥ : SimpleGraph Unit) (fun _ ↦ 0) fun _ _ ↦ 0 :=
      ⟨.of_subsingleton, fun _ ↦ le_rfl, fun _ _ p _ ↦ by simp⟩
    refine ⟨Option Unit, inferInstance, _, _, _, some (), fun _ ↦ none,
      hT.addLeaf () (h0 x (Finset.mem_singleton_self x)), by simp, by simp, by simp, ?_, ?_, ?_⟩
    · rintro (_ | ⟨⟩)
      · simp [isLeaf_addLeaf_none]
      · refine iff_of_true ⟨none, rfl, ?_⟩ (Or.inl rfl)
        rintro (_ | u) hu
        exacts [rfl, absurd hu (by simp)]
    · intro y hy
      rw [Finset.mem_singleton.1 hy]
      simp [addLeafDist]
    · intro y hy z hz hyz
      exact absurd ((Finset.mem_singleton.1 hy).trans (Finset.mem_singleton.1 hz).symm) hyz
  | succ n ih =>
    intro S hS h c h0 hc hu
    -- Two points `a` and `b` with the largest product.
    obtain ⟨⟨a, b⟩, hab, hmax⟩ := S.offDiag.exists_max_image (fun p ↦ c p.1 p.2) (by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < S.card by omega)
      exact ⟨(a, b), Finset.mem_offDiag.2 ⟨ha, hb, hab⟩⟩)
    obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.1 hab
    simp only at ha hb hne
    have hmax' {x y : X} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) : c x y ≤ c a b :=
      hmax (x, y) (Finset.mem_offDiag.2 ⟨hx, hy, hxy⟩)
    have hcab := hc a ha b hb hne
    have hcba := hc b hb a ha hne.symm
    have hmem {x : X} (hx : x ∈ S.erase b) : x ≠ b ∧ x ∈ S := Finset.mem_erase.1 hx
    have hab' : a ∈ S.erase b := Finset.mem_erase.2 ⟨hne, ha⟩
    -- The tree without `b`, and with a shorter edge at `a`.
    obtain ⟨V, hV, G, w, L, o, φ, hT, hcard, hinj, hφo, hleaf, hLo, hL⟩ := ih (S.erase b)
      (by rw [Finset.card_erase_of_mem hb, hS]; omega) (Function.update h a (c a b)) c
      (fun x hx ↦ by
        rcases eq_or_ne x a with rfl | hxa
        · simpa using hcab.2.1
        · simpa [hxa] using h0 x (hmem hx).2)
      (fun x hx y hy hxy ↦ by
        obtain ⟨h1, h2, h3⟩ := hc x (hmem hx).2 y (hmem hy).2 hxy
        refine ⟨h1, h2, ?_⟩
        rcases eq_or_ne x a with rfl | hxa
        · simpa using hmax' ha (hmem hy).2 hxy
        · simpa [hxa] using h3)
      (fun x hx y hy z hz ↦ hu x (hmem hx).2 y (hmem hy).2 z (hmem hz).2)
    set v := φ a with hv
    have hvleaf : IsLeaf G v := (hleaf v).2 (Or.inr ⟨a, hab', rfl⟩)
    have hvo : v ≠ o := hφo a hab'
    have hva {x : X} (hx : x ∈ S.erase b) (hxa : x ≠ a) : φ x ≠ v := fun h ↦ hxa (hinj hx hab' h)
    have hT' := (hT.addLeaf v (sub_nonneg.2 hcab.2.2)).addLeaf (some v)
      (sub_nonneg.2 (hcab.1 ▸ hcba.2.2 : c a b ≤ h b))
    -- The new points.
    let ψ (x : X) : Option (Option V) :=
      if x = b then none else if x = a then some none else some (some (φ x))
    have hψb : ψ b = none := by simp [ψ]
    have hψa : ψ a = some none := by simp [ψ, hne]
    have hψ {x : X} (hxb : x ≠ b) (hxa : x ≠ a) : ψ x = some (some (φ x)) := by simp [ψ, hxb, hxa]
    have hcases {x : X} (hx : x ∈ S) : x = b ∨ x = a ∨ x ≠ b ∧ x ≠ a ∧ x ∈ S.erase b := by
      by_cases h1 : x = b
      · exact Or.inl h1
      · by_cases h2 : x = a
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h1, h2, Finset.mem_erase.2 ⟨h1, hx⟩⟩)
    have hLa : L o v = c a b := by simpa using hLo a hab'
    have hLx {x : X} (hx : x ∈ S.erase b) (hxa : x ≠ a) : L o (φ x) = h x := by
      simpa [hxa] using hLo x hx
    have hLax {x : X} (hx : x ∈ S.erase b) (hxa : x ≠ a) :
        L v (φ x) = c a b + h x - 2 * c a x := by simpa [hxa] using hL a hab' x hx hxa.symm
    -- The products of `a` and `b` with the other points are the same.
    have hcx {x : X} (hx : x ∈ S.erase b) (hxa : x ≠ a) : c b x = c a x := by
      obtain ⟨hxb, hxS⟩ := hmem hx
      have h1 := hu b hb a ha x hxS hne.symm hxa.symm hxb.symm
      have h2 := hu a ha b hb x hxS hne hxb.symm hxa.symm
      rw [← hcab.1, min_eq_right (hmax' ha hxS hxa.symm)] at h1
      rw [min_eq_right (hmax' hb hxS hxb.symm)] at h2
      exact le_antisymm h2 h1
    refine ⟨Option (Option V), inferInstance, _, _, _, some (some o), ψ, hT',
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Fintype.card_option, Fintype.card_option, hcard]
      ring
    · intro x hx y hy hxy
      rcases hcases hx with rfl | rfl | ⟨hxb, hxa, hx'⟩ <;>
        rcases hcases hy with rfl | rfl | ⟨hyb, hya, hy'⟩
      · rfl
      · simp [hψa, hψb] at hxy
      · simp [hψb, hψ hyb hya] at hxy
      · simp [hψa, hψb] at hxy
      · rfl
      · simp [hψa, hψ hyb hya] at hxy
      · simp [hψb, hψ hxb hxa] at hxy
      · simp [hψa, hψ hxb hxa] at hxy
      · rw [hψ hxb hxa, hψ hyb hya] at hxy
        exact hinj hx' hy' (Option.some_injective _ (Option.some_injective _ hxy))
    · intro x hx
      rcases hcases hx with rfl | rfl | ⟨hxb, hxa, hx'⟩
      · simp [hψb]
      · simp [hψa]
      · simpa [hψ hxb hxa] using hφo x hx'
    · have hnb : ∃ u, G.Adj v u := hvleaf.exists
      rintro (_ | _ | u)
      · exact iff_of_true isLeaf_addLeaf_none (Or.inr ⟨b, hb, hψb⟩)
      · rw [isLeaf_addLeaf_some_iff ⟨none, rfl⟩]
        exact iff_of_true ⟨by simp, isLeaf_addLeaf_none⟩ (Or.inr ⟨a, ha, hψa⟩)
      · rw [isLeaf_addLeaf_some_iff ⟨none, rfl⟩, isLeaf_addLeaf_some_iff hnb, hleaf]
        constructor
        · rintro ⟨-, huv, rfl | ⟨x, hx, rfl⟩⟩
          · exact Or.inl rfl
          · have hxa : x ≠ a := fun h ↦ huv (h ▸ rfl)
            exact Or.inr ⟨x, (hmem hx).2, hψ (hmem hx).1 hxa⟩
        · rintro (h1 | ⟨x, hx, h1⟩)
          · obtain rfl := Option.some_injective _ (Option.some_injective _ h1)
            exact ⟨by simpa using hvo.symm, hvo.symm, Or.inl rfl⟩
          · rcases hcases hx with rfl | rfl | ⟨hxb, hxa, hx'⟩
            · simp [hψb] at h1
            · simp [hψa] at h1
            · rw [hψ hxb hxa] at h1
              obtain rfl := Option.some_injective _ (Option.some_injective _ h1)
              exact ⟨by simpa using hva hx' hxa, hva hx' hxa, Or.inr ⟨x, hx', rfl⟩⟩
    · intro x hx
      rw [hT'.dist_comm]
      rcases hcases hx with rfl | rfl | ⟨hxb, hxa, hx'⟩
      · rw [hψb]
        simp only [addLeafDist]
        rw [hT.dist_comm, hLa]
        ring
      · rw [hψa]
        simp only [addLeafDist]
        rw [hT.dist_comm, hLa]
        ring
      · rw [hψ hxb hxa]
        simp only [addLeafDist]
        rw [hT.dist_comm, hLx hx' hxa]
    · have hbx {x : X} (hx : x ∈ S.erase b) (hxa : x ≠ a) :
          addLeafDist (addLeafDist L v (h a - c a b)) (some v) (h b - c a b) (ψ b) (ψ x) =
            h b + h x - 2 * c b x := by
        rw [hψb, hψ (hmem hx).1 hxa]
        simp only [addLeafDist]
        rw [hLax hx hxa, hcx hx hxa]
        ring
      have hax {x : X} (hx : x ∈ S.erase b) (hxa : x ≠ a) :
          addLeafDist (addLeafDist L v (h a - c a b)) (some v) (h b - c a b) (ψ a) (ψ x) =
            h a + h x - 2 * c a x := by
        rw [hψa, hψ (hmem hx).1 hxa]
        simp only [addLeafDist]
        rw [hLax hx hxa]
        ring
      have hba : addLeafDist (addLeafDist L v (h a - c a b)) (some v) (h b - c a b) (ψ b) (ψ a) =
          h b + h a - 2 * c b a := by
        rw [hψa, hψb]
        simp only [addLeafDist]
        rw [hT.dist_self, ← hcab.1]
        ring
      intro x hx y hy hxy
      have hsymm {x y : X} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
          (h1 : addLeafDist (addLeafDist L v (h a - c a b)) (some v) (h b - c a b) (ψ x) (ψ y) =
            h x + h y - 2 * c x y) :
          addLeafDist (addLeafDist L v (h a - c a b)) (some v) (h b - c a b) (ψ y) (ψ x) =
            h y + h x - 2 * c y x := by
        rw [hT'.dist_comm, h1, (hc x hx y hy hxy).1]
        ring
      rcases hcases hx with rfl | rfl | ⟨hxb, hxa, hx'⟩ <;>
        rcases hcases hy with rfl | rfl | ⟨hyb, hya, hy'⟩
      · exact absurd rfl hxy
      · exact hba
      · exact hbx hy' hya
      · exact hsymm hy hx hxy.symm hba
      · exact absurd rfl hxy
      · exact hax hy' hya
      · exact hsymm hy hx hxy.symm (hbx hx' hxa)
      · exact hsymm hy hx hxy.symm (hax hx' hxa)
      · rw [hψ hxb hxa, hψ hyb hya]
        simpa [addLeafDist, hxa, hya] using hL x hx' y hy' hxy

/-! ### Chains -/

section Chains

variable {X : Type*} [PseudoMetricSpace X] {δ : ℝ} {o x y z : X} {T : Set X} {t : ℝ}

/-- The graph on `T` that joins two points if their Gromov product at `o` is at least `t`. -/
def productGraph (o : X) (T : Set X) (t : ℝ) : SimpleGraph T where
  Adj x y := x ≠ y ∧ t ≤ gromovProduct o (x : X) y
  symm := ⟨fun x y h ↦ ⟨h.1.symm, by rw [gromovProduct_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem productGraph_mono {t' : ℝ} (h : t ≤ t') : productGraph o T t' ≤ productGraph o T t :=
  fun _ _ h' ↦ ⟨h'.1, h.trans h'.2⟩

/-- The largest `t` such that `x` and `y` are connected in `T` by a chain of points with consecutive
Gromov products at least `t`. -/
noncomputable def chainProduct (o : X) (T : Set X) (x y : T) : ℝ :=
  sSup {t | (productGraph o T t).Reachable x y}

private theorem gromovProduct_mem {x y : T} (hxy : x ≠ y) :
    gromovProduct o (x : X) y ∈ {t | (productGraph o T t).Reachable x y} :=
  SimpleGraph.Adj.reachable ⟨hxy, le_rfl⟩

private theorem le_dist_of_reachable {x y : T} (hxy : x ≠ y)
    (h : (productGraph o T t).Reachable x y) : t ≤ dist o x := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => exact absurd rfl hxy
  | cons h _ => exact h.2.trans (gromovProduct_le_dist_left _ _ _)

private theorem bddAbove {x y : T} (hxy : x ≠ y) :
    BddAbove {t | (productGraph o T t).Reachable x y} :=
  ⟨dist o x, fun _ h ↦ le_dist_of_reachable hxy h⟩

theorem gromovProduct_le_chainProduct {x y : T} (hxy : x ≠ y) :
    gromovProduct o (x : X) y ≤ chainProduct o T x y :=
  le_csSup (bddAbove hxy) (gromovProduct_mem hxy)

theorem chainProduct_le_dist {x y : T} (hxy : x ≠ y) : chainProduct o T x y ≤ dist o x :=
  csSup_le ⟨_, gromovProduct_mem hxy⟩ fun _ h ↦ le_dist_of_reachable hxy h

theorem chainProduct_comm (x y : T) : chainProduct o T x y = chainProduct o T y x := by
  simp only [chainProduct, SimpleGraph.reachable_comm]

/-- The products defined by chains are ultrametric. -/
theorem min_chainProduct_le {x y z : T} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    min (chainProduct o T x y) (chainProduct o T y z) ≤ chainProduct o T x z := by
  refine le_of_forall_lt fun t ht ↦ ?_
  obtain ⟨h1, h2⟩ := lt_min_iff.1 ht
  obtain ⟨t₁, ht₁, h1⟩ := exists_lt_of_lt_csSup ⟨_, gromovProduct_mem hxy⟩ h1
  obtain ⟨t₂, ht₂, h2⟩ := exists_lt_of_lt_csSup ⟨_, gromovProduct_mem hyz⟩ h2
  refine (lt_min h1 h2).trans_le (le_csSup (bddAbove hxz) ?_)
  exact (SimpleGraph.Reachable.mono (productGraph_mono (min_le_left _ _)) ht₁).trans
    (SimpleGraph.Reachable.mono (productGraph_mono (min_le_right _ _)) ht₂)

/-- In a `δ`-hyperbolic space the products defined by chains in a set of at most `2 ^ k + 1` points
exceed the Gromov products by at most `k δ`. -/
theorem _root_.Metric.IsGromovHyperbolicWith.chainProduct_le (h : IsGromovHyperbolicWith δ X)
    [Finite T] {k : ℕ} (hk : Nat.card T ≤ 2 ^ k + 1) {x y : T} (hxy : x ≠ y) :
    chainProduct o T x y ≤ gromovProduct o (x : X) y + k * δ := by
  refine csSup_le ⟨_, gromovProduct_mem hxy⟩ fun t ht ↦ ?_
  obtain ⟨p, hp⟩ := SimpleGraph.Reachable.exists_isPath ht
  have h1 := h.le_gromovProduct_of_chain o (fun i ↦ (p.getVert i : X)) (k := k) (m := p.length)
    (Nat.one_le_iff_ne_zero.2 fun h0 ↦ hxy (Walk.eq_of_length_eq_zero h0))
    (by have := hp.length_lt_natCard; omega) (M := t)
    fun i hi ↦ (p.adj_getVert_succ hi).2
  simp only [Walk.getVert_zero, Walk.getVert_length] at h1
  linarith

end Chains

/-! ### Approximation by trees -/

variable {X : Type*} [PseudoMetricSpace X] {δ : ℝ}

/-- **Finite subsets of hyperbolic spaces are close to trees**: let `S` be a set of `n ≥ 2` points
of a `δ`-hyperbolic space, and `n - 2 ≤ 2 ^ k`. Then there are a tree with `2 n - 2` vertices and
edge lengths, and a map `φ` of `S` onto the leaves of the tree, injective on `S`, such that the
distance of `φ x` and `φ y` is at most `dist x y` and at least `dist x y - 2 k δ`. -/
theorem _root_.Metric.IsGromovHyperbolicWith.exists_isTreeDist (h : IsGromovHyperbolicWith δ X)
    (S : Finset X) (hS : 2 ≤ S.card) {k : ℕ} (hk : S.card - 2 ≤ 2 ^ k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (w : Sym2 V → ℝ) (L : V → V → ℝ) (φ : X → V),
      IsTreeDist G w L ∧ Fintype.card V = 2 * S.card - 2 ∧ InjOn φ S ∧
      φ '' S = {v | IsLeaf G v} ∧
      ∀ x ∈ S, ∀ y ∈ S, L (φ x) (φ y) ≤ dist x y ∧ dist x y - 2 * k * δ ≤ L (φ x) (φ y) := by
  classical
  obtain ⟨o, ho⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  have hkδ : 0 ≤ (k : ℝ) * δ := mul_nonneg k.cast_nonneg h.nonneg
  set T := S.erase o with hT
  have hTc : T.card = S.card - 1 := Finset.card_erase_of_mem ho
  have hcard : Nat.card (T : Set X) ≤ 2 ^ k + 1 := by
    rw [Nat.card_coe_set_eq, ncard_coe_finset, hTc]
    omega
  let c (x y : X) : ℝ :=
    if hxy : x ∈ (T : Set X) ∧ y ∈ (T : Set X) then chainProduct o T ⟨x, hxy.1⟩ ⟨y, hxy.2⟩ else 0
  have hc {x y : X} (hx : x ∈ T) (hy : y ∈ T) :
      c x y = chainProduct o (T : Set X) ⟨x, hx⟩ ⟨y, hy⟩ := by
    simp only [c]
    exact dite_eq_left ⟨hx, hy⟩
  have hne {x y : X} (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y) :
      (⟨x, hx⟩ : (T : Set X)) ≠ ⟨y, hy⟩ := fun h ↦ hxy (congrArg Subtype.val h)
  obtain ⟨V, hV, G, w, L, v, φ, hL, hcardV, hinj, hv, hleaf, h1, h2⟩ :=
    exists_isTreeDist_of_ultrametric (S.card - 2) T (by omega) (dist o) c
      (fun _ _ ↦ dist_nonneg)
      (fun x hx y hy hxy ↦ by
        rw [hc hx hy, hc hy hx]
        exact ⟨chainProduct_comm _ _, (gromovProduct_nonneg _ _ _).trans
          (gromovProduct_le_chainProduct (hne hx hy hxy)), chainProduct_le_dist (hne hx hy hxy)⟩)
      (fun x hx y hy z hz hxy hyz hxz ↦ by
        rw [hc hx hy, hc hy hz, hc hx hz]
        exact min_chainProduct_le (hne hx hy hxy) (hne hy hz hyz) (hne hx hz hxz))
  let ψ (x : X) : V := if x = o then v else φ x
  have hψo : ψ o = v := by simp [ψ]
  have hψ {x : X} (hx : x ≠ o) : ψ x = φ x := by simp [ψ, hx]
  have hmem {x : X} (hx : x ∈ S) (hxo : x ≠ o) : x ∈ T := Finset.mem_erase.2 ⟨hxo, hx⟩
  refine ⟨V, hV, G, w, L, ψ, hL, by omega, ?_, ?_, fun x hx y hy ↦ ?_⟩
  · intro x hx y hy hxy
    by_cases hxo : x = o <;> by_cases hyo : y = o
    · rw [hxo, hyo]
    · rw [hxo, hψo, hψ hyo] at hxy
      exact absurd hxy.symm (hv y (hmem hy hyo))
    · rw [hyo, hψo, hψ hxo] at hxy
      exact absurd hxy (hv x (hmem hx hxo))
    · rw [hψ hxo, hψ hyo] at hxy
      exact hinj (hmem hx hxo) (hmem hy hyo) hxy
  · ext u
    refine Iff.trans ?_ (hleaf u).symm
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxo : x = o
      · exact Or.inl (hxo ▸ hψo)
      · exact Or.inr ⟨x, hmem hx hxo, (hψ hxo).symm⟩
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨o, ho, hψo⟩
      · exact ⟨x, (Finset.mem_erase.1 hx).2, hψ (Finset.mem_erase.1 hx).1⟩
  · by_cases hxo : x = o <;> by_cases hyo : y = o
    · rw [hxo, hyo, hL.dist_self, dist_self]
      constructor <;> linarith
    · rw [hxo, hψo, hψ hyo, h1 y (hmem hy hyo)]
      constructor <;> linarith
    · rw [hyo, hψo, hψ hxo, hL.dist_comm, h1 x (hmem hx hxo), dist_comm x o]
      constructor <;> linarith
    · rcases eq_or_ne x y with rfl | hxy
      · rw [hL.dist_self, dist_self]
        constructor <;> linarith
      · rw [hψ hxo, hψ hyo, h2 x (hmem hx hxo) y (hmem hy hyo) hxy, hc (hmem hx hxo) (hmem hy hyo)]
        have h3 := hne (hmem hx hxo) (hmem hy hyo) hxy
        have h4 := gromovProduct_le_chainProduct (o := o) h3
        have h5 := h.chainProduct_le (o := o) hcard h3
        simp only [gromovProduct_eq] at h4 h5
        constructor <;> linarith

/-- **Finite `0`-hyperbolic spaces are sets of leaves of trees**, with the same distances. For four
points the tree has six vertices. -/
theorem _root_.Metric.IsGromovHyperbolicWith.exists_isTreeDist_zero (h : IsGromovHyperbolicWith 0 X)
    (S : Finset X) (hS : 2 ≤ S.card) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (w : Sym2 V → ℝ) (L : V → V → ℝ) (φ : X → V),
      IsTreeDist G w L ∧ Fintype.card V = 2 * S.card - 2 ∧ InjOn φ S ∧
      φ '' S = {v | IsLeaf G v} ∧ ∀ x ∈ S, ∀ y ∈ S, L (φ x) (φ y) = dist x y := by
  obtain ⟨V, hV, G, w, L, φ, h1, h2, h3, h4, h5⟩ := h.exists_isTreeDist S hS (k := S.card - 2)
    Nat.lt_two_pow_self.le
  refine ⟨V, hV, G, w, L, φ, h1, h2, h3, h4, fun x hx y hy ↦ ?_⟩
  obtain ⟨h6, h7⟩ := h5 x hx y hy
  rw [mul_zero, sub_zero] at h7
  exact le_antisymm h6 h7

/-- **Finite subsets of a hyperbolic space are close to trees, with a constant that depends only on
`δ` and the number of points.** This is Lemma 8.4.15 of D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry* (2001). -/
theorem exists_forall_isTreeDist (δ : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Type*) [PseudoMetricSpace X], IsGromovHyperbolicWith δ X →
      ∀ S : Finset X, S.card = n →
        ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (w : Sym2 V → ℝ) (L : V → V → ℝ)
          (φ : X → V), IsTreeDist G w L ∧ Fintype.card V = 2 * n - 2 ∧ InjOn φ S ∧
            φ '' S = {v | IsLeaf G v} ∧ ∀ x ∈ S, ∀ y ∈ S, |dist x y - L (φ x) (φ y)| ≤ C := by
  refine ⟨2 * n * |δ|, by positivity, fun X _ h S hS ↦ ?_⟩
  obtain ⟨V, hV, G, w, L, φ, h1, h2, h3, h4, h5⟩ := h.exists_isTreeDist S (hS ▸ hn) (k := n)
    (by rw [hS]; exact (Nat.sub_le _ _).trans Nat.lt_two_pow_self.le)
  refine ⟨V, hV, G, w, L, φ, h1, hS ▸ h2, h3, h4, fun x hx y hy ↦ ?_⟩
  obtain ⟨h6, h7⟩ := h5 x hx y hy
  rw [abs_of_nonneg (sub_nonneg.2 h6), abs_of_nonneg h.nonneg]
  linarith

end TopComb.GromovHyperbolic
