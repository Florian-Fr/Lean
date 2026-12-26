module

public import TopComb.ComplexPolytopes.Basic
public import TopComb.PosetProducts.ProductCohenMacaulay

/-!
# Complex polytopes from graded posets

In examples the faces of a complex polytope are indexed by a combinatorially defined poset `X`. A
`GradedFamily X V` is an order embedding of a finite bounded poset `X`, graded by a rank function
with `rank ⊤ = dim V + 1`, into the affine subspaces of `V`, such that `⊥` goes to the empty set and
`⊤` to `V`. The dimensions of the subspaces are then determined by the poset.

* `TopComb.ComplexPolytopes.GradedFamily.affineRank_apply`: the rank of the subspace of `x` is the
  rank of `x`.
* `TopComb.ComplexPolytopes.GradedFamily.isComplexPolytope`: a condition on the intervals of `X` of
  length two and three implies that the subspaces are the faces of a complex polytope.
* `TopComb.ComplexPolytopes.GradedFamily.isComplexPolytope_of_isHomotopyCohenMacaulay`: if the
  proper part of `X` is homotopy Cohen–Macaulay, the condition on intervals of length two is enough.
* `TopComb.ComplexPolytopes.GradedFamily.isRegularComplexPolytope`: regularity by symmetries of `X`
  that are induced by unitary affine maps.
* `TopComb.ComplexPolytopes.GradedFamily.isHomotopyCohenMacaulay_flagComplex_iff`: the flag complex
  is a copy of the order complex of the proper part of `X`.
-/

@[expose] public section

open Finset Module PreAbstractSimplicialComplex TauCeti TauCeti.AbstractSimplicialComplex
  TauCeti.PreAbstractSimplicialComplex TopologicalSpace

namespace TopComb.ComplexPolytopes

/-- In a finite poset with two comparable elements whose order complex is connected up to the
dimension, the Hasse diagram is a connected graph. -/
theorem connected_hasse_of_isConnBelowDim {Y : Type*} [PartialOrder Y] [Finite Y]
    (h : IsConnBelowDim (orderComplex Y).toPreAbstractSimplicialComplex) {a b : Y} (hab : a < b) :
    (SimpleGraph.hasse Y).Connected := by
  classical
  have hmem : ({a, b} : Finset Y) ∈ (orderComplex Y).toPreAbstractSimplicialComplex := by
    refine mem_orderComplex_iff'.2 ⟨by simp, ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro p (rfl | rfl) q (rfl | rfl)
    exacts [.inl le_rfl, .inl hab.le, .inr hab.le, .inl le_rfl]
  have h' := h _ hmem
  rw [card_pair hab.ne] at h'
  exact isConnBelow_one_orderComplex_iff.1 h'

/-- An isomorphism of posets is an isomorphism of the Hasse diagrams. -/
def hasseIso {X Y : Type*} [PartialOrder X] [PartialOrder Y] (e : X ≃o Y) :
    SimpleGraph.hasse X ≃g SimpleGraph.hasse Y where
  toEquiv := e.toEquiv
  map_rel_iff' {a b} := by
    change e a ⋖ e b ∨ e b ⋖ e a ↔ a ⋖ b ∨ b ⋖ a
    rw [apply_covBy_apply_iff e, apply_covBy_apply_iff e]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The image of an affine subspace under a bijective affine map. -/
theorem map_eq_of_forall_mem_iff (g : V ≃ᵃⁱ[ℂ] V) {F G : AffineSubspace ℂ V}
    (h : ∀ x, x ∈ F ↔ g x ∈ G) : F.map g.toAffineEquiv.toAffineMap = G := by
  ext y
  rw [AffineSubspace.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h x).1 hx
  · intro hy
    refine ⟨g.symm y, (h _).2 ?_, g.apply_symm_apply y⟩
    rwa [g.apply_symm_apply]

/-- An order embedding of a graded bounded poset `X` into the affine subspaces of `V`, such that `⊥`
goes to the empty set, `⊤` to `V`, and the rank of `⊤` is `dim V + 1`. -/
structure GradedFamily (X : Type*) [PartialOrder X] [BoundedOrder X] (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  /-- The order embedding. -/
  toEmbedding : X ↪o AffineSubspace ℂ V
  /-- The rank function. -/
  rank : X → ℕ
  map_bot : toEmbedding ⊥ = ⊥
  map_top : toEmbedding ⊤ = ⊤
  rank_bot : rank ⊥ = 0
  rank_top : rank ⊤ = finrank ℂ V + 1
  rank_strictMono : StrictMono rank
  exists_between : ∀ x y, x < y → rank x + 2 ≤ rank y → ∃ z, x < z ∧ z < y

namespace GradedFamily

variable {X : Type*} [PartialOrder X] [BoundedOrder X] (f : GradedFamily X V)

/-- The family of the subspaces. -/
def faces : Set (AffineSubspace ℂ V) := Set.range f.toEmbedding

theorem mem_faces (x : X) : f.toEmbedding x ∈ f.faces := Set.mem_range_self x

/-- An element of rank `k` strictly between two elements. -/
theorem exists_rank_eq {x y : X} (h : x < y) {k : ℕ} (hx : f.rank x < k) (hy : k < f.rank y) :
    ∃ z, x < z ∧ z < y ∧ f.rank z = k := by
  induction hn : f.rank y - f.rank x using Nat.strong_induction_on generalizing x y with
  | _ n ih =>
    obtain ⟨z, hxz, hzy⟩ := f.exists_between x y h (by omega)
    have h₁ := f.rank_strictMono hxz
    have h₂ := f.rank_strictMono hzy
    rcases lt_trichotomy (f.rank z) k with hz | hz | hz
    · obtain ⟨w, hw, hw', hk⟩ := ih (f.rank y - f.rank z) (by omega) hzy hz hy rfl
      exact ⟨w, hxz.trans hw, hw', hk⟩
    · exact ⟨z, hxz, hzy, hz⟩
    · obtain ⟨w, hw, hw', hk⟩ := ih (f.rank z - f.rank x) (by omega) hxz hx hz rfl
      exact ⟨w, hw, hw'.trans hzy, hk⟩

/-- An element of rank `k` between two elements. -/
theorem exists_rank_eq_of_le {x y : X} (h : x ≤ y) {k : ℕ} (hx : f.rank x ≤ k) (hy : k ≤ f.rank y) :
    ∃ z, x ≤ z ∧ z ≤ y ∧ f.rank z = k := by
  rcases hx.eq_or_lt with hx | hx
  · exact ⟨x, le_rfl, h, hx⟩
  rcases hy.eq_or_lt with hy | hy
  · exact ⟨y, h, le_rfl, hy.symm⟩
  obtain ⟨z, h₁, h₂, h₃⟩ := f.exists_rank_eq (h.lt_of_ne fun h => by rw [h] at hx; omega) hx hy
  exact ⟨z, h₁.le, h₂.le, h₃⟩

/-- Between two elements whose ranks differ by at least three there is a chain of two elements. -/
theorem exists_lt_lt {x y : X} (h : x < y) (hxy : f.rank x + 3 ≤ f.rank y) :
    ∃ z w, x < z ∧ z < w ∧ w < y := by
  obtain ⟨w, hw, hwy, hk⟩ := f.exists_rank_eq h (k := f.rank x + 2) (by omega) (by omega)
  obtain ⟨z, hz, hzw⟩ := f.exists_between x w hw hk.ge
  exact ⟨z, w, hz, hzw, hwy⟩

/-- Elements of a chain are ordered by their ranks. -/
theorem le_of_rank_le {C : Set X} (hC : IsChain (· ≤ ·) C) {x y : X} (hx : x ∈ C) (hy : y ∈ C)
    (h : f.rank x ≤ f.rank y) : x ≤ y := by
  rcases hC.total hx hy with h' | h'
  · exact h'
  · exact (h'.eq_of_not_lt fun hlt => (f.rank_strictMono hlt).not_ge h).ge

/-- A maximal chain contains an element of each rank. -/
theorem exists_mem_rank_eq [Finite X] {C : Set X} (hC : IsMaxChain (· ≤ ·) C) {k : ℕ}
    (hk : k ≤ finrank ℂ V + 1) : ∃ x ∈ C, f.rank x = k := by
  by_contra! hcon
  obtain ⟨x, ⟨hxC, hx⟩, hxmax⟩ := Set.exists_max_image {x | x ∈ C ∧ f.rank x ≤ k} f.rank
    (Set.toFinite _) ⟨⊥, hC.bot_mem, by rw [f.rank_bot]; exact Nat.zero_le k⟩
  obtain ⟨y, ⟨hyC, hy⟩, hymin⟩ := Set.exists_min_image {x | x ∈ C ∧ k ≤ f.rank x} f.rank
    (Set.toFinite _) ⟨⊤, hC.top_mem, by rw [f.rank_top]; exact hk⟩
  have hx' := hx.lt_of_ne (hcon x hxC)
  have hy' := hy.lt_of_ne (hcon y hyC).symm
  have hxy : x < y := (f.le_of_rank_le hC.1 hxC hyC (hx.trans hy)).lt_of_ne fun h => by
    rw [h] at hx'
    omega
  obtain ⟨z, hxz, hzy, hz⟩ := f.exists_rank_eq hxy hx' hy'
  have hins : IsChain (· ≤ ·) (insert z C) := hC.1.insert fun w hw _ => by
    rcases le_total (f.rank w) k with h | h
    · exact .inr ((f.le_of_rank_le hC.1 hw hxC (hxmax w ⟨hw, h⟩)).trans hxz.le)
    · exact .inl (hzy.le.trans (f.le_of_rank_le hC.1 hyC hw (hymin w ⟨hw, h⟩)))
  have h := hC.2 hins (Set.subset_insert z C)
  exact hcon z (h ▸ Set.mem_insert z C) hz

variable [FiniteDimensional ℂ V]

/-- **The dimensions of the subspaces are determined by the poset.** -/
theorem affineRank_apply (x : X) : affineRank (f.toEmbedding x) = f.rank x := by
  have hmono : StrictMono fun x => affineRank (f.toEmbedding x) := fun x y h =>
    affineRank_strictMono (f.toEmbedding.strictMono h)
  have htop : affineRank (f.toEmbedding ⊤) = finrank ℂ V + 1 := by rw [f.map_top, affineRank_top]
  apply le_antisymm
  · induction hn : finrank ℂ V + 1 - f.rank x using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      rcases eq_top_or_lt_top x with rfl | hx
      · rw [htop, f.rank_top]
      · have hr := f.rank_strictMono hx
        rw [f.rank_top] at hr
        obtain ⟨y, hxy, -, hy⟩ := f.exists_rank_eq_of_le hx.le (k := f.rank x + 1) (by omega)
          (by rw [f.rank_top]; omega)
        have h₁ := ih _ (by omega) y rfl
        have h₂ := hmono (hxy.lt_of_ne fun h => by rw [h] at hy; omega)
        dsimp only at h₂
        omega
  · induction hn : f.rank x using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      rcases eq_bot_or_bot_lt x with rfl | hx
      · rw [← hn, f.rank_bot]
        exact Nat.zero_le _
      · have hr := f.rank_strictMono hx
        rw [f.rank_bot] at hr
        obtain ⟨y, -, hxy, hy⟩ := f.exists_rank_eq_of_le hx.le (k := f.rank x - 1)
          (by rw [f.rank_bot]; omega) (by omega)
        have h₁ := ih _ (by omega) y rfl
        have h₂ := hmono (hxy.lt_of_ne fun h => by rw [h] at hy; omega)
        dsimp only at h₂
        omega

omit [FiniteDimensional ℂ V] in
/-- The elements of `X` between two elements and the faces between the corresponding faces. -/
noncomputable def iooIso (x y : X) : Set.Ioo x y ≃o
    {H : AffineSubspace ℂ V // H ∈ f.faces ∧ f.toEmbedding x < H ∧ H < f.toEmbedding y} where
  toEquiv := Equiv.ofBijective (fun z => ⟨f.toEmbedding z.1, f.mem_faces _,
      f.toEmbedding.strictMono z.2.1, f.toEmbedding.strictMono z.2.2⟩)
    ⟨fun z w h => Subtype.ext (f.toEmbedding.injective (congrArg Subtype.val h)), by
      rintro ⟨_, ⟨z, rfl⟩, h₁, h₂⟩
      exact ⟨⟨z, f.toEmbedding.lt_iff_lt.1 h₁, f.toEmbedding.lt_iff_lt.1 h₂⟩, rfl⟩⟩
  map_rel_iff' {z w} := f.toEmbedding.le_iff_le (a := z.1) (b := w.1)

omit [FiniteDimensional ℂ V] in
/-- The proper part of `X` and the proper faces. -/
noncomputable def properFaceIso : Set.Ioo (⊥ : X) ⊤ ≃o ProperFace f.faces where
  toEquiv := Equiv.ofBijective (fun z => ⟨f.toEmbedding z.1, f.mem_faces _,
      fun h => z.2.1.ne' (f.toEmbedding.injective (h.trans f.map_bot.symm)),
      fun h => z.2.2.ne (f.toEmbedding.injective (h.trans f.map_top.symm))⟩)
    ⟨fun z w h => Subtype.ext (f.toEmbedding.injective (congrArg Subtype.val h)), by
      rintro ⟨_, ⟨z, rfl⟩, h₁, h₂⟩
      refine ⟨⟨z, bot_lt_iff_ne_bot.2 ?_, lt_top_iff_ne_top.2 ?_⟩, rfl⟩
      · rintro rfl
        exact h₁ f.map_bot
      · rintro rfl
        exact h₂ f.map_top⟩
  map_rel_iff' {z w} := f.toEmbedding.le_iff_le (a := z.1) (b := w.1)

/-- **Complex polytopes from graded posets.** If every interval of length two of `X` has at least
two elements in its interior, and the Hasse diagrams of the open intervals of length at least three
are connected, the subspaces are the faces of a complex polytope. -/
theorem isComplexPolytope [Finite X]
    (h2 : ∀ x y, x < y → f.rank y = f.rank x + 2 → ∃ z w, z ≠ w ∧ (x < z ∧ z < y) ∧ x < w ∧ w < y)
    (h3 : ∀ x y, x < y → f.rank x + 3 ≤ f.rank y → (SimpleGraph.hasse (Set.Ioo x y)).Connected) :
    IsComplexPolytope f.faces where
  finite := Set.finite_range _
  bot_mem := ⟨⊥, f.map_bot⟩
  top_mem := ⟨⊤, f.map_top⟩
  connected := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h hr
    rw [f.affineRank_apply, f.affineRank_apply] at hr
    exact (SimpleGraph.Iso.connected_iff (hasseIso (f.iooIso x y))).1
      (h3 x y (f.toEmbedding.lt_iff_lt.1 h) hr)
  exists_two := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h k hx hy
    rw [f.affineRank_apply] at hx hy
    have hxy := f.toEmbedding.lt_iff_lt.1 h
    obtain ⟨u, hxu, huy, hu⟩ := f.exists_rank_eq_of_le hxy.le (k := k - 1) (by omega) (by omega)
    have huy' := huy.lt_of_ne fun h => by rw [h] at hu; omega
    obtain ⟨v, huv, hvy, hv⟩ := f.exists_rank_eq_of_le huy (k := k + 1) (by omega) (by omega)
    obtain ⟨z, w, hzw, ⟨h₁, h₂⟩, h₃, h₄⟩ :=
      h2 u v (huv.lt_of_ne fun h => by rw [h] at hu; omega) (by omega)
    have key (z : X) (h₁ : u < z) (h₂ : z < v) : f.toEmbedding x < f.toEmbedding z ∧
        f.toEmbedding z < f.toEmbedding y ∧ affineRank (f.toEmbedding z) = k := by
      have h₁' := f.rank_strictMono h₁
      have h₂' := f.rank_strictMono h₂
      exact ⟨f.toEmbedding.strictMono (hxu.trans_lt h₁), f.toEmbedding.strictMono (h₂.trans_le hvy),
        by rw [f.affineRank_apply]; omega⟩
    exact ⟨_, f.mem_faces z, _, f.mem_faces w, f.toEmbedding.injective.ne hzw, key z h₁ h₂,
      key w h₃ h₄⟩

/-- **Complex polytopes from Cohen–Macaulay posets.** If every interval of length two of `X` has at
least two elements in its interior, and the proper part of `X` is homotopy Cohen–Macaulay, the
subspaces are the faces of a complex polytope. -/
theorem isComplexPolytope_of_isHomotopyCohenMacaulay [Finite X] [DecidableEq X]
    (h2 : ∀ x y, x < y → f.rank y = f.rank x + 2 → ∃ z w, z ≠ w ∧ (x < z ∧ z < y) ∧ x < w ∧ w < y)
    (h : IsHomotopyCohenMacaulay
      (orderComplex (Set.Ioo (⊥ : X) ⊤)).toPreAbstractSimplicialComplex) :
    IsComplexPolytope f.faces := by
  refine f.isComplexPolytope h2 fun x y hxy hr => ?_
  obtain ⟨z, w, h₁, h₂, h₃⟩ := f.exists_lt_lt hxy hr
  exact connected_hasse_of_isConnBelowDim
    (PosetProducts.isHomotopyCohenMacaulay_orderComplex_Ioo_iff.1 h x y hxy)
    (a := ⟨z, h₁, h₂.trans h₃⟩) (b := ⟨w, h₁.trans h₂, h₃⟩) h₂

omit [FiniteDimensional ℂ V] in
/-- The flag complex is homotopy Cohen–Macaulay if and only if the proper part of `X` is. -/
theorem isHomotopyCohenMacaulay_flagComplex_iff [DecidableEq X] [DecidableEq (ProperFace f.faces)] :
    IsHomotopyCohenMacaulay (flagComplex f.faces) ↔ IsHomotopyCohenMacaulay
      (orderComplex (Set.Ioo (⊥ : X) ⊤)).toPreAbstractSimplicialComplex :=
  (isHomotopyCohenMacaulay_orderComplex_congr f.properFaceIso).symm

omit [FiniteDimensional ℂ V] in
/-- The flag complex is Cohen–Macaulay if and only if the proper part of `X` is. -/
theorem isCohenMacaulay_flagComplex_iff [DecidableEq X] [DecidableEq (ProperFace f.faces)]
    {R : Type*} [CommRing R] : IsCohenMacaulay R (flagComplex f.faces) ↔ IsCohenMacaulay R
      (orderComplex (Set.Ioo (⊥ : X) ⊤)).toPreAbstractSimplicialComplex :=
  (isCohenMacaulay_orderComplex_congr f.properFaceIso).symm

omit [FiniteDimensional ℂ V] in
/-- The flags are the images of the maximal chains of `X`. -/
theorem exists_isMaxChain_of_isFlag {Φ : Set (AffineSubspace ℂ V)} (h : IsFlag f.faces Φ) :
    ∃ C : Set X, IsMaxChain (· ≤ ·) C ∧ f.toEmbedding '' C = Φ := by
  obtain ⟨hsub, hch, hmax⟩ := h
  have himage : f.toEmbedding '' (f.toEmbedding ⁻¹' Φ) = Φ := Set.image_preimage_eq_of_subset hsub
  refine ⟨f.toEmbedding ⁻¹' Φ, ⟨fun x hx y hy hxy => ?_, fun C hC hsubC => ?_⟩, himage⟩
  · exact (hch hx hy (f.toEmbedding.injective.ne hxy)).imp f.toEmbedding.le_iff_le.1
      f.toEmbedding.le_iff_le.1
  · have h := hmax (f.toEmbedding '' C) (Set.image_subset_range _ _) (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      exact (hC hx hy fun h => hxy (congrArg _ h)).imp f.toEmbedding.le_iff_le.2
        f.toEmbedding.le_iff_le.2) (himage.symm.subset.trans (Set.image_mono hsubC))
    rw [h, Set.preimage_image_eq _ f.toEmbedding.injective]

omit [FiniteDimensional ℂ V] in
/-- **Regularity by symmetries of the poset.** The polytope is regular if for any two maximal chains
of `X` an automorphism of `X` that is induced by a unitary affine map takes the first chain to the
second. -/
theorem isRegularComplexPolytope (hf : IsComplexPolytope f.faces)
    (h : ∀ C D : Set X, IsMaxChain (· ≤ ·) C → IsMaxChain (· ≤ ·) D →
      ∃ (g : V ≃ᵃⁱ[ℂ] V) (e : X ≃o X), (∀ x, (f.toEmbedding x).map g.toAffineEquiv.toAffineMap =
        f.toEmbedding (e x)) ∧ e '' C = D) :
    IsRegularComplexPolytope f.faces := by
  refine ⟨hf, fun Φ Ψ hΦ hΨ => ?_⟩
  obtain ⟨C, hC, rfl⟩ := f.exists_isMaxChain_of_isFlag hΦ
  obtain ⟨D, hD, rfl⟩ := f.exists_isMaxChain_of_isFlag hΨ
  obtain ⟨g, e, hg, rfl⟩ := h C D hC hD
  refine ⟨g, ?_, ?_⟩
  · rw [faces, ← Set.range_comp, show AffineSubspace.map _ ∘ f.toEmbedding = f.toEmbedding ∘ e from
      funext hg, Set.range_comp, e.surjective.range_eq, Set.image_univ]
  · rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun x _ => hg x

omit [FiniteDimensional ℂ V] in
/-- **Regularity by a base flag.** The polytope is regular if there is a chain `C₀` of `X` such that
every maximal chain is contained in the image of `C₀` under an automorphism of `X` that is induced
by a unitary affine map. -/
theorem isRegularComplexPolytope_of_base (hf : IsComplexPolytope f.faces) {C₀ : Set X}
    (hC₀ : IsChain (· ≤ ·) C₀) (h : ∀ D : Set X, IsMaxChain (· ≤ ·) D →
      ∃ (g : V ≃ᵃⁱ[ℂ] V) (e : X ≃o X), (∀ x, (f.toEmbedding x).map g.toAffineEquiv.toAffineMap =
        f.toEmbedding (e x)) ∧ D ⊆ e '' C₀) :
    IsRegularComplexPolytope f.faces := by
  have h' (D : Set X) (hD : IsMaxChain (· ≤ ·) D) : ∃ (g : V ≃ᵃⁱ[ℂ] V) (e : X ≃o X),
      (∀ x, (f.toEmbedding x).map g.toAffineEquiv.toAffineMap = f.toEmbedding (e x)) ∧
        e '' C₀ = D := by
    obtain ⟨g, e, hg, hsub⟩ := h D hD
    refine ⟨g, e, hg, (hD.2 ?_ hsub).symm⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact (hC₀ hx hy fun h => hxy (congrArg _ h)).imp e.le_iff_le.2 e.le_iff_le.2
  refine f.isRegularComplexPolytope hf fun C D hC hD => ?_
  obtain ⟨g, e, hg, rfl⟩ := h' C hC
  obtain ⟨g', e', hg', rfl⟩ := h' D hD
  refine ⟨g.symm.trans g', e.symm.trans e', fun x => ?_, ?_⟩
  · have h₁ := hg (e.symm x)
    rw [e.apply_symm_apply] at h₁
    change _ = f.toEmbedding (e' (e.symm x))
    rw [← h₁, ← hg', AffineSubspace.map_map]
    congr 1
    ext v
    simp
  · rw [← Set.image_comp]
    refine Set.image_congr fun x _ => ?_
    simp

end GradedFamily

end TopComb.ComplexPolytopes
