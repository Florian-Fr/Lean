module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Order.Closure
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

@[expose] public section

/-!
# Selection of bundles of marked points

Finite averaging over permutations of slots, used to choose bundles of points.

* `exists_uniform_mark_selection`: a permutation of a finite slot set with many good marked
  pairs exists, by a double count over all permutations.
* `Slot m a b`, `bundleUnion`, `markSlot`: `m` left and `m` right bundles of sizes `a` and `b`.
* `exists_dense_bundles`: under the connected pair property for `a + b` points, some
  assignment `π` of the points to bundles has `2 m² ≤ (a + b) (a + b - 1) · |bundleEdges π|`,
  where `bundleEdges π` are the left-right bundle pairs connected in the closure of their
  union.
* `markedPoint`, `carrier`: the marked point of a bundle and the closure of a union of bundles,
  with disjointness of carriers of disjoint bundles (`carrier_disjoint`).
-/

noncomputable section
open Finset
namespace TopComb.SurfaceRadon

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

omit [Fintype ι] in
theorem swap_preserves (U : Finset ι) {p q : ι} (hp : p ∈ U) (hq : q ∈ U)
    (x : ι) : Equiv.swap p q x ∈ U ↔ x ∈ U := by
  rw [Equiv.swap_apply_def]
  split_ifs with h₁ h₂
  · subst x
    simp [hp,hq]
  · subst x
    simp [hp,hq]
  · rfl

omit [Fintype ι] in
theorem perm_two_marks (U : Finset ι) {p q x y : ι}
    (hp : p ∈ U) (hq : q ∈ U) (hpq : p ≠ q)
    (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    ∃ σ : Equiv.Perm ι, U.map σ.toEmbedding = U ∧ σ p = x ∧ σ q = y := by
  let τ := Equiv.swap p x
  let ρ := Equiv.swap (τ q) y
  have htq : τ q ∈ U := (swap_preserves U hp hx q).2 hq
  have hpx : τ p=x := Equiv.swap_apply_left _ _
  have hxq : x ≠ τ q := by
    intro h
    exact hpq (τ.injective (hpx.trans h))
  let σ := τ.trans ρ
  have hσ (z : ι) : σ z ∈ U ↔ z ∈ U :=
    (swap_preserves U htq hy (τ z)).trans (swap_preserves U hp hx z)
  refine ⟨σ,?_,?_,?_⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨s,hs,rfl⟩ := mem_map.mp hz
      exact (hσ s).2 hs
    · intro hz
      exact mem_map.mpr ⟨σ.symm z,(hσ (σ.symm z)).1 (by simpa using hz),σ.apply_symm_apply z⟩
  · change ρ (τ p)=x
    rw [hpx]
    exact Equiv.swap_apply_of_ne_of_ne hxq hxy
  · exact Equiv.swap_apply_left _ _

/-- The image of `U` under the permutation `π`. -/
def permView (U : Finset ι) (π : Equiv.Perm ι) := U.map π.toEmbedding

/-- `1` if the marks `π x`, `π y` are good for the image of `U` under `π`, else `0`. -/
def markIndicator (Good : Finset ι → ι → ι → Prop) (U : Finset ι)
    (π : Equiv.Perm ι) (x y : ι) : ℕ := by
  classical
  exact if Good (permView U π) (π x) (π y) then 1 else 0

theorem mark_sum_congr (Good : Finset ι → ι → ι → Prop) (U : Finset ι)
    {p q x y : ι} (hp : p ∈ U) (hq : q ∈ U) (hpq : p ≠ q)
    (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    (∑ π : Equiv.Perm ι, markIndicator Good U π p q) =
      ∑ π : Equiv.Perm ι, markIndicator Good U π x y := by
  classical
  obtain ⟨σ,hσ,hp',hq'⟩ := perm_two_marks U hp hq hpq hx hy hxy
  let e : Equiv.Perm ι ≃ Equiv.Perm ι :=
    { toFun := fun π => σ.trans π
      invFun := fun π => σ.symm.trans π
      left_inv := by intro π; ext z; simp
      right_inv := by intro π; ext z; simp }
  have he (π : Equiv.Perm ι) : permView U (e π) = permView U π := by
    change U.map (σ.toEmbedding.trans π.toEmbedding) = U.map π.toEmbedding
    rw [← Finset.map_map,hσ]
  symm
  refine Fintype.sum_equiv e _ _ ?_
  intro π
  unfold markIndicator
  rw [he]
  change (if Good (permView U π) (π x) (π y) then 1 else 0) =
    (if Good (permView U π) (π (σ p)) (π (σ q)) then 1 else 0)
  rw [hp',hq']

omit [Fintype ι] in
theorem indicator_pairs_lower (Good : Finset ι → ι → ι → Prop) (U : Finset ι)
    (hSym : ∀ S x y, Good S x y → Good S y x)
    (hGood : ∀ π : Equiv.Perm ι, ∃ x ∈ permView U π, ∃ y ∈ permView U π,
      x ≠ y ∧ Good (permView U π) x y) (π : Equiv.Perm ι) :
    2 ≤ ∑ xy ∈ U.offDiag, markIndicator Good U π xy.1 xy.2 := by
  classical
  obtain ⟨u,hu,v,hv,huv,hg⟩ := hGood π
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hv
  have hxy : x ≠ y := fun h => huv (congrArg π h)
  have hset : ({(x,y),(y,x)} : Finset (ι × ι)) ⊆
      U.offDiag.filter (fun xy => Good (permView U π) (π xy.1) (π xy.2)) := by
    intro xy h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hx,hy,hxy⟩,hg⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hy,hx,hxy.symm⟩,hSym _ _ _ hg⟩
  have hn : (x,y) ≠ (y,x) := fun h => hxy (congrArg Prod.fst h)
  simpa only [markIndicator,Finset.sum_boole,Nat.cast_id] using
    (show 2 ≤ (U.offDiag.filter (fun xy => Good (permView U π) (π xy.1) (π xy.2))).card by
      have h := card_le_card hset
      simpa [hn] using h)

theorem mark_pair_double_count (Good : Finset ι → ι → ι → Prop) (U : Finset ι)
    (hSym : ∀ S x y, Good S x y → Good S y x)
    (hGood : ∀ π : Equiv.Perm ι, ∃ x ∈ permView U π, ∃ y ∈ permView U π,
      x ≠ y ∧ Good (permView U π) x y)
    {p q : ι} (hp : p ∈ U) (hq : q ∈ U) (hpq : p ≠ q) :
    2 * Fintype.card (Equiv.Perm ι) ≤
      (U.card*(U.card-1)) * ∑ π : Equiv.Perm ι, markIndicator Good U π p q := by
  classical
  have h : ∀ xy ∈ U.offDiag, (∑ π : Equiv.Perm ι, markIndicator Good U π xy.1 xy.2) =
      ∑ π : Equiv.Perm ι, markIndicator Good U π p q := by
    intro xy hxy
    obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.mp hxy
    exact (mark_sum_congr Good U hp hq hpq hx hy hne).symm
  calc
    2 * Fintype.card (Equiv.Perm ι) = ∑ π : Equiv.Perm ι, 2 := by simp [mul_comm]
    _ ≤ ∑ π : Equiv.Perm ι, ∑ xy ∈ U.offDiag, markIndicator Good U π xy.1 xy.2 :=
      Finset.sum_le_sum fun π _ => indicator_pairs_lower Good U hSym hGood π
    _ = ∑ xy ∈ U.offDiag, ∑ π : Equiv.Perm ι, markIndicator Good U π xy.1 xy.2 :=
      Finset.sum_comm
    _ = ∑ _xy ∈ U.offDiag, ∑ π : Equiv.Perm ι, markIndicator Good U π p q :=
      Finset.sum_congr rfl h
    _ = _ := by rw
        [Finset.sum_const,Finset.offDiag_card,smul_eq_mul,Nat.mul_sub_left_distrib,Nat.mul_one]

/-- The indices `j` whose marks `π (p j)`, `π (q j)` are good for the image of `U j` under `π`. -/
def goodIndices {I : Type*} [Fintype I]
    (Good : Finset ι → ι → ι → Prop) (U : I → Finset ι) (p q : I → ι)
    (π : Equiv.Perm ι) : Finset I := by
  classical
  exact Finset.univ.filter (fun j => Good (permView (U j) π) (π (p j)) (π (q j)))

/-- Averaging is a finite double count on permutations; no probability
space, independence between different pairs, or conditional
probability semantics is assumed. -/
theorem exists_uniform_mark_selection {I : Type*} [Fintype I]
    (Good : Finset ι → ι → ι → Prop) (U : I → Finset ι) (p q : I → ι)
    (c : ℕ) (hcard : ∀ j, (U j).card=c)
    (hp : ∀ j, p j ∈ U j) (hq : ∀ j, q j ∈ U j) (hpq : ∀ j, p j ≠ q j)
    (hSym : ∀ S x y, Good S x y → Good S y x)
    (hGood : ∀ j (π : Equiv.Perm ι), ∃ x ∈ permView (U j) π,
      ∃ y ∈ permView (U j) π, x ≠ y ∧ Good (permView (U j) π) x y) :
    ∃ π : Equiv.Perm ι, 2 * Fintype.card I ≤ (c*(c-1)) * (goodIndices Good U p q π).card := by
  classical
  let n := Fintype.card (Equiv.Perm ι)
  have hn : 0 < n := Fintype.card_pos
  have hcount (π : Equiv.Perm ι) : (goodIndices Good U p q π).card =
      ∑ j : I, markIndicator Good (U j) π (p j) (q j) := by
    simp [goodIndices,markIndicator]
  have hsum : 2 * Fintype.card I * n ≤ (c*(c-1)) * ∑ π : Equiv.Perm ι,
      (goodIndices Good U p q π).card := by
    calc
      2 * Fintype.card I * n = ∑ _j : I, 2*n := by simp; ac_rfl
      _ ≤ ∑ j : I, (c*(c-1)) * ∑ π : Equiv.Perm ι, markIndicator Good (U j) π (p j) (q j) := by
        apply Finset.sum_le_sum
        intro j _
        have h := mark_pair_double_count Good (U j) hSym (hGood j) (hp j) (hq j) (hpq j)
        rw [hcard] at h
        exact h
      _ = _ := by rw [← Finset.mul_sum,Finset.sum_comm]; simp only [hcount]
  let f (π : Equiv.Perm ι) := (goodIndices Good U p q π).card
  have hne : (Finset.univ : Finset (Equiv.Perm ι)).Nonempty := Finset.univ_nonempty
  obtain ⟨π,_,he⟩ := Finset.exists_mem_eq_sup _ hne f
  have hMax (ρ : Equiv.Perm ι) : f ρ ≤ f π := by
    rw [← he]
    exact Finset.le_sup (f := f) (Finset.mem_univ ρ)
  refine ⟨π,?_⟩
  have h := hsum.trans (Nat.mul_le_mul_left _ (show (∑ ρ : Equiv.Perm ι, f ρ) ≤ n*f π by
    calc
      _ ≤ ∑ _ρ : Equiv.Perm ι, f π := Finset.sum_le_sum (fun ρ _ => hMax ρ)
      _ = _ := by simp [n]))
  have hh : (2 * Fintype.card I)*n ≤ ((c*(c-1))*f π)*n := by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h
  exact Nat.le_of_mul_le_mul_right hh hn

/-- Slots of `m` left bundles of size `a` and `m` right bundles of size `b`. -/
abbrev Slot (m a b : ℕ) := (Fin m × Fin a) ⊕ (Fin m × Fin b)
/-- The vertices of a bipartite graph with two parts `Fin m`. -/
abbrev Vertex (m : ℕ) := Fin m ⊕ Fin m

/-- The bundle of a slot. -/
def owner {m a b : ℕ} : Slot m a b → Vertex m
  | Sum.inl (i,_) => Sum.inl i
  | Sum.inr (j,_) => Sum.inr j

/-- The slots of the `i`-th left bundle. -/
def leftSlots {m a b : ℕ} (i : Fin m) : Finset (Slot m a b) :=
  Finset.univ.map
    ⟨fun k : Fin a => Sum.inl (i,k),by intro x y h; exact congrArg Prod.snd (Sum.inl.inj h)⟩

/-- The slots of the `j`-th right bundle. -/
def rightSlots {m a b : ℕ} (j : Fin m) : Finset (Slot m a b) :=
  Finset.univ.map
    ⟨fun k : Fin b => Sum.inr (j,k),by intro x y h; exact congrArg Prod.snd (Sum.inr.inj h)⟩

/-- The slots of the left bundle `i` and the right bundle `j`. -/
def bundleUnion {m a b : ℕ} (ij : Fin m × Fin m) : Finset (Slot m a b) :=
  leftSlots ij.1 ∪ rightSlots ij.2

theorem leftSlots_iff {m a b : ℕ} (i : Fin m) (s : Slot m a b) :
    s ∈ leftSlots i ↔ owner s = Sum.inl i := by
  cases s with
  | inl s =>
    rcases s with ⟨j,k⟩
    constructor
    · intro hs
      obtain ⟨l,_,he⟩ := Finset.mem_map.mp hs
      change Sum.inl (i,l) = Sum.inl (j,k) at he
      exact congrArg Sum.inl (congrArg Prod.fst (Sum.inl.inj he)).symm
    · intro he
      have hh : j=i := Sum.inl.inj he
      subst j
      exact Finset.mem_map.mpr ⟨k,Finset.mem_univ _,rfl⟩
  | inr s => simp [leftSlots,owner]

theorem rightSlots_iff {m a b : ℕ} (j : Fin m) (s : Slot m a b) :
    s ∈ rightSlots j ↔ owner s = Sum.inr j := by
  cases s with
  | inl s => simp [rightSlots,owner]
  | inr s =>
    rcases s with ⟨i,k⟩
    constructor
    · intro hs
      obtain ⟨l,_,he⟩ := Finset.mem_map.mp hs
      change Sum.inr (j,l) = Sum.inr (i,k) at he
      exact congrArg Sum.inr (congrArg Prod.fst (Sum.inr.inj he)).symm
    · intro he
      have hh : i=j := Sum.inr.inj he
      subst i
      exact Finset.mem_map.mpr ⟨k,Finset.mem_univ _,rfl⟩

theorem bundleUnion_card {m a b : ℕ} (ij : Fin m × Fin m) :
    (bundleUnion (a := a) (b := b) ij).card = a+b := by
  rw [bundleUnion,Finset.card_union_of_disjoint]
  · simp [leftSlots,rightSlots]
  · rw [Finset.disjoint_left]
    intro s hs ht
    exact Sum.inl_ne_inr (((leftSlots_iff ij.1 s).mp hs).symm.trans
      ((rightSlots_iff ij.2 s).mp ht))

/-- The first slot of a bundle, which holds its marked point. -/
def markSlot {m a b : ℕ} (ha : 0<a) (hb : 0<b) : Vertex m → Slot m a b
  | Sum.inl i => Sum.inl (i,⟨0,ha⟩)
  | Sum.inr j => Sum.inr (j,⟨0,hb⟩)

@[simp] theorem owner_markSlot {m a b : ℕ} (ha : 0<a) (hb : 0<b) (v : Vertex m) :
    owner (markSlot ha hb v) = v := by cases v <;> rfl

section Closure

variable {X : Type*} [TopologicalSpace X] {m a b : ℕ}
variable (cl : ClosureOperator (Set X)) (lab : Slot m a b → X)

/-- The points of the slots `x` and `y` are joined by a path in the closure of the points of `U`. -/
def routeGood (U : Finset (Slot m a b)) (x y : Slot m a b) : Prop :=
  ∃ γ : Path (lab x) (lab y), Set.range γ ⊆ cl (lab '' (U : Set (Slot m a b)))

theorem routeGood_symm (U : Finset (Slot m a b)) (x y : Slot m a b)
    (h : routeGood cl lab U x y) : routeGood cl lab U y x := by
  obtain ⟨γ,hγ⟩ := h
  exact ⟨γ.symm,by rwa [Path.symm_range]⟩

/-- Among every `c` points of `P` some two are joined by a path in the closure of these points. -/
def ConnectedPairProperty (P : Set X) (c : ℕ) : Prop :=
  ∀ U : Finset X, U.card=c → (U : Set X) ⊆ P →
    ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ ∃ γ : Path x y, Set.range γ ⊆ cl (U : Set X)

/-- `P` is Radon-free for `cl`: the closures of two disjoint nonempty subsets of `P` are
disjoint. -/
def RadonFreeOn (P : Set X) : Prop :=
  ∀ A B : Set X, A ⊆ P → B ⊆ P → A.Nonempty → B.Nonempty →
    Disjoint A B → Disjoint (cl A) (cl B)

/-- The pairs of bundles whose marked points are joined by a path in the closure of their union. -/
def bundleEdges (ha : 0<a) (hb : 0<b) (π : Equiv.Perm (Slot m a b)) :
    Finset (Fin m × Fin m) :=
  goodIndices (routeGood cl lab) bundleUnion
    (fun ij => markSlot ha hb (Sum.inl ij.1))
    (fun ij => markSlot ha hb (Sum.inr ij.2)) π

theorem bundleEdges_mem (ha : 0<a) (hb : 0<b) (π : Equiv.Perm (Slot m a b))
    (ij : Fin m × Fin m) :
    ij ∈ bundleEdges cl lab ha hb π ↔
      routeGood cl lab (permView (bundleUnion ij) π)
        (π (markSlot ha hb (Sum.inl ij.1))) (π (markSlot ha hb (Sum.inr ij.2))) := by
  classical
  simp [bundleEdges,goodIndices]

theorem exists_dense_bundles (ha : 0<a) (hb : 0<b)
    (hlab : Function.Injective lab)
    (hpair : ConnectedPairProperty cl (Set.range lab) (a+b)) :
    ∃ π : Equiv.Perm (Slot m a b), 2*m*m ≤ ((a+b)*(a+b-1))*(bundleEdges cl lab ha hb π).card := by
  classical
  have hGood (ij : Fin m × Fin m) (π : Equiv.Perm (Slot m a b)) :
      ∃ x ∈ permView (bundleUnion ij) π, ∃ y ∈ permView (bundleUnion ij) π,
        x ≠ y ∧ routeGood cl lab (permView (bundleUnion ij) π) x y := by
    let U := permView (bundleUnion ij) π
    have hc : (U.image lab).card = a+b := by
      rw [Finset.card_image_of_injective _ hlab,show U.card=(bundleUnion (a := a) (b
          := b) ij).card by simp [U,permView],bundleUnion_card]
    have hsub : (U.image lab : Set X) ⊆ Set.range lab := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨x,rfl⟩
    obtain ⟨x,hx,y,hy,hxy,γ,hγ⟩ := hpair (U.image lab) hc hsub
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
    refine ⟨s,hs,t,ht,fun h => hxy (congrArg lab h),γ,?_⟩
    simpa only [Finset.coe_image] using hγ
  obtain ⟨π,hπ⟩ := exists_uniform_mark_selection (routeGood cl lab) bundleUnion
    (fun ij => markSlot ha hb (Sum.inl ij.1))
    (fun ij => markSlot ha hb (Sum.inr ij.2)) (a+b) bundleUnion_card
    (fun ij => Finset.mem_union_left _ ((leftSlots_iff ij.1 _).2 (owner_markSlot ha hb _)))
    (fun ij => Finset.mem_union_right _ ((rightSlots_iff ij.2 _).2 (owner_markSlot ha hb _)))
    (fun _ => Sum.inl_ne_inr) (routeGood_symm cl lab) hGood
  exact ⟨π,by simpa only [Fintype.card_prod,Fintype.card_fin,Nat.mul_assoc,bundleEdges] using hπ⟩

/-- The marked point of a bundle. -/
def markedPoint (ha : 0<a) (hb : 0<b) (π : Equiv.Perm (Slot m a b))
    (v : Vertex m) : X := lab (π (markSlot ha hb v))

/-- The closure of the points of the bundles in `T`. -/
def carrier (π : Equiv.Perm (Slot m a b)) (T : Set (Vertex m)) : Set X :=
  cl ((lab ∘ π) '' (owner ⁻¹' T))

omit [TopologicalSpace X] in
theorem carrier_mono (π : Equiv.Perm (Slot m a b))
    {T T' : Set (Vertex m)} (h : T ⊆ T') :
    carrier cl lab π T ⊆ carrier cl lab π T' :=
  cl.monotone (Set.image_mono (Set.preimage_mono h))

omit [TopologicalSpace X] in
theorem markedPoint_mem_carrier (ha : 0<a) (hb : 0<b) (π : Equiv.Perm (Slot m a b))
    (v : Vertex m) {T : Set (Vertex m)} (hv : v ∈ T) :
    markedPoint lab ha hb π v ∈ carrier cl lab π T :=
  cl.le_closure _ ⟨markSlot ha hb v,by simpa using hv,rfl⟩

omit [TopologicalSpace X] in
theorem pair_carrier_eq (π : Equiv.Perm (Slot m a b)) (ij : Fin m × Fin m) :
    carrier cl lab π {Sum.inl ij.1,Sum.inr ij.2} =
      cl (lab '' (permView (bundleUnion ij) π : Set (Slot m a b))) := by
  have he : owner ⁻¹' ({Sum.inl ij.1,Sum.inr ij.2} : Set (Vertex m)) =
      (bundleUnion (a := a) (b := b) ij : Set (Slot m a b)) := by
    ext x
    change owner x ∈ ({Sum.inl ij.1,Sum.inr ij.2} : Set (Vertex m)) ↔ x ∈ bundleUnion ij
    simp [bundleUnion,leftSlots_iff,rightSlots_iff]
  rw [carrier,permView,Finset.coe_map,Set.image_image,he]
  rfl

omit [TopologicalSpace X] in
theorem carrier_disjoint (ha : 0<a) (hb : 0<b) (π : Equiv.Perm (Slot m a b))
    (hlab : Function.Injective lab) (hRadon : RadonFreeOn cl (Set.range lab))
    {S T : Set (Vertex m)} (hS : S.Nonempty) (hT : T.Nonempty) (hd : Disjoint S T) :
    Disjoint (carrier cl lab π S) (carrier cl lab π T) := by
  apply hRadon
  · exact fun _ ⟨s,_,hs⟩ => ⟨π s,hs⟩
  · exact fun _ ⟨s,_,hs⟩ => ⟨π s,hs⟩
  · obtain ⟨v,hv⟩ := hS
    exact ⟨markedPoint lab ha hb π v,markSlot ha hb v,by simpa using hv,rfl⟩
  · obtain ⟨v,hv⟩ := hT
    exact ⟨markedPoint lab ha hb π v,markSlot ha hb v,by simpa using hv,rfl⟩
  · rw [Set.disjoint_left] at hd ⊢
    rintro z ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
    have hst : t=s := π.injective (hlab he)
    subst t
    exact hd hs ht

/-- A path joining the marked points of a connected pair of bundles inside the closure of their
union. -/
def bundleRoute (ha : 0<a) (hb : 0<b) (π : Equiv.Perm (Slot m a b))
    (ij : Fin m × Fin m) (hij : ij ∈ bundleEdges cl lab ha hb π) :
    Path (markedPoint lab ha hb π (Sum.inl ij.1)) (markedPoint lab ha hb π (Sum.inr ij.2)) :=
  Classical.choose ((bundleEdges_mem cl lab ha hb π ij).mp hij)

theorem bundleRoute_carried (ha : 0<a) (hb : 0<b) (π : Equiv.Perm (Slot m a b))
    (ij : Fin m × Fin m) (hij : ij ∈ bundleEdges cl lab ha hb π) :
    Set.range (bundleRoute cl lab ha hb π ij hij) ⊆
      carrier cl lab π {Sum.inl ij.1,Sum.inr ij.2} := by
  rw [pair_carrier_eq]
  exact Classical.choose_spec ((bundleEdges_mem cl lab ha hb π ij).mp hij)

end Closure
