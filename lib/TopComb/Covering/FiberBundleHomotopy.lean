module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.FiberBundle.Trivialization
public import Mathlib.Topology.Homotopy.Contractible
public import TopComb.TransformationGroups.NumerableRefinement
public import TopComb.TransformationGroups.PrincipalBundleMaps

/-!
# Pullbacks of a fibre bundle along homotopic maps

Let `p : E → B` be a locally trivial map with fibre `F`: each point of `B` is in the base set of a
trivialization `Bundle.Trivialization F p`. No structure group is given, and nothing is assumed on
`F`. The base spaces of the pullbacks are paracompact Hausdorff
spaces.

* `TopComb.exists_homeomorph_bottom_top`: for a locally trivial map `p : E → X × [0, 1]`, the parts
  of `E` over `X × 0` and `X × 1` are homeomorphic over `X`.
* `TopComb.exists_homeomorph_inducedBundle_of_homotopic`: the pullbacks of a locally trivial map
  along homotopic maps are homeomorphic over their base.
* `TopComb.exists_homeomorph_prod_of_contractibleSpace`: a locally trivial map with a contractible
  base is trivial.

The proof is the classical one: there is a partition of unity `(ν_j)` on `X` such that over the
support of each `ν_j` the interval has a subdivision whose parts are in base sets of
trivializations, and the part of `E` over the graph of a function `s : X → [0, 1]` is moved to the
part over the graph of `s + ν_j` along these trivializations. The functions `ν_j` are added one
after the other, in the order given by a linear order of the index set; near each point of `X` only
finitely many steps are not the identity.
-/

@[expose] public section

noncomputable section

open Set Topology Function unitInterval Bundle

namespace TopComb

namespace BundleShift

variable {X E F : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace F]
  {p : E → X × I}

/-- The part of `E` over the graph of a function `s : X → [0, 1]`. -/
def graphPart (p : E → X × I) (s : X → I) : Set E := {e | (p e).2 = s (p e).1}

/-- Two maps `f`, `g` which are inverse homeomorphisms between the parts of `E` over the graphs of
two functions, and which preserve the projection to `X`. -/
structure IsShift (p : E → X × I) (s t : X → I) (f g : E → E) : Prop where
  mapsTo : MapsTo f (graphPart p s) (graphPart p t)
  mapsTo_inv : MapsTo g (graphPart p t) (graphPart p s)
  fst_eq : ∀ e ∈ graphPart p s, (p (f e)).1 = (p e).1
  fst_inv_eq : ∀ e ∈ graphPart p t, (p (g e)).1 = (p e).1
  continuousOn : ContinuousOn f (graphPart p s)
  continuousOn_inv : ContinuousOn g (graphPart p t)
  left_inv : ∀ e ∈ graphPart p s, g (f e) = e
  right_inv : ∀ e ∈ graphPart p t, f (g e) = e

omit [TopologicalSpace X] in
theorem IsShift.symm {s t : X → I} {f g : E → E} (h : IsShift p s t f g) : IsShift p t s g f :=
  ⟨h.mapsTo_inv, h.mapsTo, h.fst_inv_eq, h.fst_eq, h.continuousOn_inv, h.continuousOn,
    h.right_inv, h.left_inv⟩

omit [TopologicalSpace X] in
theorem isShift_id (s : X → I) : IsShift p s s id id :=
  ⟨mapsTo_id _, mapsTo_id _, fun _ _ ↦ rfl, fun _ _ ↦ rfl, continuousOn_id, continuousOn_id,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

omit [TopologicalSpace X] in
theorem IsShift.trans {s t u : X → I} {f g f' g' : E → E} (h : IsShift p s t f g)
    (h' : IsShift p t u f' g') : IsShift p s u (f' ∘ f) (g ∘ g') where
  mapsTo := h'.mapsTo.comp h.mapsTo
  mapsTo_inv := h.mapsTo_inv.comp h'.mapsTo_inv
  fst_eq e he := (h'.fst_eq _ (h.mapsTo he)).trans (h.fst_eq e he)
  fst_inv_eq e he := (h.fst_inv_eq _ (h'.mapsTo_inv he)).trans (h'.fst_inv_eq e he)
  continuousOn := h'.continuousOn.comp h.continuousOn h.mapsTo
  continuousOn_inv := h.continuousOn_inv.comp h'.continuousOn_inv h'.mapsTo_inv
  left_inv e he := (congrArg g (h'.left_inv _ (h.mapsTo he))).trans (h.left_inv e he)
  right_inv e he := (congrArg f' (h.right_inv _ (h'.mapsTo_inv he))).trans (h'.right_inv e he)

omit [TopologicalSpace X] in
theorem IsShift.congr {s t : X → I} {f g f' g' : E → E} (h : IsShift p s t f g)
    (hf : EqOn f' f (graphPart p s)) (hg : EqOn g' g (graphPart p t)) :
    IsShift p s t f' g' where
  mapsTo := h.mapsTo.congr hf.symm
  mapsTo_inv := h.mapsTo_inv.congr hg.symm
  fst_eq e he := (congrArg (fun e ↦ (p e).1) (hf he)).trans (h.fst_eq e he)
  fst_inv_eq e he := (congrArg (fun e ↦ (p e).1) (hg he)).trans (h.fst_inv_eq e he)
  continuousOn := h.continuousOn.congr hf
  continuousOn_inv := h.continuousOn_inv.congr hg
  left_inv e he := by rw [hf he, hg (h.mapsTo he), h.left_inv e he]
  right_inv e he := by rw [hg he, hf (h.mapsTo_inv he), h.right_inv e he]

/-! ### One step -/

open Classical in
/-- Move a point of `E` to the height `c` in a trivialization, if the points of the base with the
old and the new height are in the base set. -/
def move (τ : Trivialization F p) (c : I) (e : E) : E :=
  if p e ∈ τ.baseSet ∧ ((p e).1, c) ∈ τ.baseSet then
    τ.toOpenPartialHomeomorph.symm (((p e).1, c), (τ e).2) else e

theorem move_of_mem (τ : Trivialization F p) {c : I} {e : E} (h : p e ∈ τ.baseSet)
    (h' : ((p e).1, c) ∈ τ.baseSet) :
    move τ c e = τ.toOpenPartialHomeomorph.symm (((p e).1, c), (τ e).2) := ite_eq_left ⟨h, h'⟩

theorem move_eq_self (τ : Trivialization F p) {c : I} {e : E} (h : (p e).2 = c) :
    move τ c e = e := by
  subst h
  by_cases h : p e ∈ τ.baseSet
  · rw [move_of_mem τ h h]
    exact τ.symm_apply_mk_proj (τ.mem_source.2 h)
  · exact ite_eq_right fun h' ↦ h h'.1

theorem proj_move (τ : Trivialization F p) {c : I} {e : E} (h : p e ∈ τ.baseSet)
    (h' : ((p e).1, c) ∈ τ.baseSet) : p (move τ c e) = ((p e).1, c) := by
  rw [move_of_mem τ h h']
  exact τ.proj_symm_apply' h'

theorem move_move (τ : Trivialization F p) {c : I} {e : E} (h : p e ∈ τ.baseSet)
    (h' : ((p e).1, c) ∈ τ.baseSet) : move τ (p e).2 (move τ c e) = e := by
  have h1 := proj_move τ h h'
  rw [move_of_mem τ (h1 ▸ h') (by rw [h1]; exact h), h1, move_of_mem τ h h',
    τ.apply_symm_apply' h']
  exact τ.symm_apply_mk_proj (τ.mem_source.2 h)

variable {s t : X → I}

private theorem continuousOn_move (hs : Continuous s) (ht : Continuous t) (hp : Continuous p)
    (τ : Trivialization F p)
    (h : ∀ x ∈ closure {x | s x ≠ t x}, (x, s x) ∈ τ.baseSet ∧ (x, t x) ∈ τ.baseSet) :
    ContinuousOn (fun e ↦ move τ (t (p e).1) e) (graphPart p s) := by
  intro e he
  by_cases hx : (p e).1 ∈ closure {x | s x ≠ t x}
  · have hW : IsOpen {x : X | (x, s x) ∈ τ.baseSet ∧ (x, t x) ∈ τ.baseSet} :=
      (τ.open_baseSet.preimage (continuous_id.prodMk hs)).inter
        (τ.open_baseSet.preimage (continuous_id.prodMk ht))
    have hpx : Continuous fun e ↦ (p e).1 := continuous_fst.comp hp
    have hnhds : (fun e ↦ (p e).1) ⁻¹' {x : X | (x, s x) ∈ τ.baseSet ∧ (x, t x) ∈ τ.baseSet} ∈
        𝓝 e := (hW.preimage hpx).mem_nhds (h _ hx)
    have hbase : p e ∈ τ.baseSet := by
      have := (h _ hx).1
      rwa [← show (p e).2 = s (p e).1 from he] at this
    have hc : ContinuousAt (fun e' ↦ τ.toOpenPartialHomeomorph.symm
        (((p e').1, t (p e').1), (τ e').2)) e := by
      refine ContinuousAt.comp (x := e) (τ.toOpenPartialHomeomorph.continuousAt_symm ?_) ?_
      · exact τ.mem_target.2 (h _ hx).2
      · exact (hpx.prodMk (ht.comp hpx)).continuousAt.prodMk
          (τ.continuousAt (τ.mem_source.2 hbase)).snd
    refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds hnhds, self_mem_nhdsWithin] with e' h1 h2
      refine move_of_mem τ ?_ h1.2
      have := h1.1
      rwa [← show (p e').2 = s (p e').1 from h2] at this
    · exact move_of_mem τ hbase (h _ hx).2
  · have hnhds : (fun e ↦ (p e).1) ⁻¹' (closure {x | s x ≠ t x})ᶜ ∈ 𝓝 e :=
      (isClosed_closure.isOpen_compl.preimage (continuous_fst.comp hp)).mem_nhds hx
    have hid (e' : E) (h1 : (p e').1 ∉ closure {x | s x ≠ t x}) (h2 : e' ∈ graphPart p s) :
        move τ (t (p e').1) e' = e' :=
      move_eq_self τ ((show (p e').2 = s (p e').1 from h2).trans
        (not_not.1 fun h3 ↦ h1 (subset_closure h3)))
    refine continuousWithinAt_id.congr_of_eventuallyEq ?_ (hid e hx he)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hnhds, self_mem_nhdsWithin] with e' h1 h2
    exact hid e' h1 h2

/-- If the points of both graphs are in the base set of a trivialization wherever the two functions
are different, then the part of `E` over the first graph can be moved to the part over the second
graph. -/
theorem isShift_move (hs : Continuous s) (ht : Continuous t) (hp : Continuous p)
    (τ : Trivialization F p)
    (h : ∀ x ∈ closure {x | s x ≠ t x}, (x, s x) ∈ τ.baseSet ∧ (x, t x) ∈ τ.baseSet) :
    IsShift p s t (fun e ↦ move τ (t (p e).1) e) (fun e ↦ move τ (s (p e).1) e) := by
  have key {s t : X → I}
      (h : ∀ x ∈ closure {x | s x ≠ t x}, (x, s x) ∈ τ.baseSet ∧ (x, t x) ∈ τ.baseSet)
      (e : E) (he : e ∈ graphPart p s) :
      p (move τ (t (p e).1) e) = ((p e).1, t (p e).1) ∧
        move τ (s (p e).1) (move τ (t (p e).1) e) = e := by
    have he' : (p e).2 = s (p e).1 := he
    by_cases hx : s (p e).1 = t (p e).1
    · rw [move_eq_self τ (he'.trans hx)]
      exact ⟨Prod.ext rfl (he'.trans hx), move_eq_self τ he'⟩
    · obtain ⟨h1, h2⟩ := h _ (subset_closure hx)
      have h3 : p e ∈ τ.baseSet := by rwa [← he'] at h1
      refine ⟨proj_move τ h3 h2, ?_⟩
      rw [← he']
      exact move_move τ h3 h2
  have h' : ∀ x ∈ closure {x | t x ≠ s x}, (x, t x) ∈ τ.baseSet ∧ (x, s x) ∈ τ.baseSet := by
    intro x hx
    simp only [ne_comm (a := t _)] at hx
    exact (h x hx).symm
  refine ⟨fun e he ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_,
    continuousOn_move hs ht hp τ h, continuousOn_move ht hs hp τ h', fun e he ↦ ?_, fun e he ↦ ?_⟩
  · change (p _).2 = t (p _).1
    rw [(key h e he).1]
  · change (p _).2 = s (p _).1
    rw [(key h' e he).1]
  · exact (congrArg Prod.fst (key h e he).1 :)
  · exact (congrArg Prod.fst (key h' e he).1 :)
  · rw [(key h e he).1]
    exact (key h e he).2
  · rw [(key h' e he).1]
    exact (key h' e he).2

/-! ### The steps over a subdivision of the interval -/

/-- The height reached after `k` parts of a subdivision `c`, on the way from `a` to `b`. -/
def climb (c : ℕ → I) (a b : I) (k : ℕ) : I := a ⊔ (b ⊓ c k)

theorem climb_of_le {c : ℕ → I} {a b : I} {k : ℕ} (h : c k ≤ a) : climb c a b k = a :=
  sup_eq_left.2 (inf_le_right.trans h)

theorem climb_of_ge {c : ℕ → I} {a b : I} {k : ℕ} (h : b ≤ c k) : climb c a b k = a ⊔ b :=
  congrArg (a ⊔ ·) (inf_eq_left.2 h)

/-- Move a point from the height `a` to the height `b` through the parts of a subdivision `c`. -/
def up (τ : ℕ → Trivialization F p) (c : ℕ → I) (a b : I) : ℕ → E → E
  | 0, e => e
  | k + 1, e => move (τ k) (climb c a b (k + 1)) (up τ c a b k e)

/-- Move a point from the height `b` to the height `a` through the parts of a subdivision `c`. -/
def down (τ : ℕ → Trivialization F p) (c : ℕ → I) (a b : I) : ℕ → E → E
  | 0, e => e
  | k + 1, e => down τ c a b k (move (τ k) (climb c a b k) e)

theorem up_eq_self (τ : ℕ → Trivialization F p) (c : ℕ → I) {a : I} (k : ℕ) {e : E}
    (h : (p e).2 = a) : up τ c a a k e = e := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [up, ih]
    exact move_eq_self _ (h.trans (sup_eq_left.2 inf_le_left).symm)

theorem isShift_up (hs : Continuous s) (ht : Continuous t)
    (hp : Continuous p) {V : Set X} (hV : closure {x | s x ≠ t x} ⊆ V)
    (τ : ℕ → Trivialization F p) {c : ℕ → I} (hc : Monotone c) (hc0 : c 0 = 0) {m : ℕ}
    (hτ : ∀ k ≤ m, ∀ x ∈ V, ∀ y, c k ≤ y → y ≤ c (k + 1) → (x, y) ∈ (τ k).baseSet) {k : ℕ}
    (hk : k ≤ m + 1) :
    IsShift p s (fun x ↦ climb c (s x) (t x) k) (fun e ↦ up τ c (s (p e).1) (t (p e).1) k e)
      (fun e ↦ down τ c (s (p e).1) (t (p e).1) k e) := by
  induction k with
  | zero =>
    have h : (fun x ↦ climb c (s x) (t x) 0) = s := funext fun x ↦ by
      rw [climb, hc0]
      exact sup_eq_left.2 (inf_le_right.trans bot_le)
    rw [h]
    exact isShift_id s
  | succ k ih =>
    have hu (k : ℕ) : Continuous fun x ↦ climb c (s x) (t x) k :=
      hs.sup (ht.inf continuous_const)
    have h2 := isShift_move (hu k) (hu (k + 1)) hp (τ k) fun x hx ↦ by
      have hx' : x ∈ {x | s x ≤ c (k + 1)} ∩ {x | c k ≤ t x} := by
        refine closure_minimal (fun x hx ↦ ?_) ((isClosed_le hs continuous_const).inter
          (isClosed_le continuous_const ht)) hx
        change climb c (s x) (t x) k ≠ climb c (s x) (t x) (k + 1) at hx
        constructor
        · by_contra h
          have h := (not_le.1 h).le
          exact hx ((climb_of_le ((hc k.le_succ).trans h)).trans (climb_of_le h).symm)
        · by_contra h
          have h := (not_le.1 h).le
          exact hx ((climb_of_ge h).trans (climb_of_ge (h.trans (hc k.le_succ))).symm)
      have hxV : x ∈ V := hV (closure_mono (fun x hx ↦ by
        intro h
        refine hx ?_
        rw [climb, climb, h, sup_eq_left.2 inf_le_left, sup_eq_left.2 inf_le_left]) hx)
      obtain ⟨h1, h2⟩ := hx'
      have h1 : s x ≤ c (k + 1) := h1
      have h2 : c k ≤ t x := h2
      refine ⟨hτ k (by omega) x hxV _ ?_ ?_, hτ k (by omega) x hxV _ ?_ ?_⟩
      · exact (le_inf h2 le_rfl).trans le_sup_right
      · exact sup_le h1 (inf_le_right.trans (hc k.le_succ))
      · exact (le_inf h2 (hc k.le_succ)).trans le_sup_right
      · exact sup_le h1 inf_le_right
    have h1 := ih (by omega)
    refine (h1.trans h2).congr (fun e he ↦ ?_) fun e he ↦ ?_
    · change _ = move (τ k) (climb c (s (p _).1) (t (p _).1) (k + 1)) _
      rw [h1.fst_eq e he]
      rfl
    · change _ = down τ c (s (p (move _ _ _)).1) (t (p (move _ _ _)).1) k _
      rw [h2.fst_inv_eq e he]
      rfl

/-! ### The steps for a list of indices -/

section Lists

variable {J : Type*} (ν : J → X → ℝ)

/-- The sum of the functions of a list of indices, cut off at `1`. -/
def height : List J → X → I
  | [], _ => 0
  | j :: L, x => projIcc 0 1 zero_le_one (height L x + ν j x)

variable (τ : J → ℕ → Trivialization F p) (c : J → ℕ → I) (m : J → ℕ)

/-- The composition of the steps for a list of indices, from the height `0` on. -/
def shiftUp : List J → E → E
  | [], e => e
  | j :: L, e => up (τ j) (c j) (height ν L (p e).1) (height ν (j :: L) (p e).1) (m j + 1)
      (shiftUp L e)

/-- The composition of the inverse steps for a list of indices, down to the height `0`. -/
def shiftDown : List J → E → E
  | [], e => e
  | j :: L, e => shiftDown L (down (τ j) (c j) (height ν L (p e).1) (height ν (j :: L) (p e).1)
      (m j + 1) e)

variable {ν τ c m}

omit [TopologicalSpace X] in
theorem height_cons_of_eq_zero {j : J} {L : List J} {x : X} (h : ν j x = 0) :
    height ν (j :: L) x = height ν L x := by
  rw [height, h, add_zero]
  exact projIcc_val _ _

omit [TopologicalSpace X] in
theorem height_le_cons (hν : ∀ j x, 0 ≤ ν j x) (j : J) (L : List J) (x : X) :
    height ν L x ≤ height ν (j :: L) x := by
  refine (projIcc_val zero_le_one (height ν L x)).symm.trans_le (monotone_projIcc _ ?_)
  exact le_add_of_nonneg_right (hν j x)

omit [TopologicalSpace X] in
theorem coe_height (hν : ∀ j x, 0 ≤ ν j x) (L : List J) (x : X) :
    (height ν L x : ℝ) = min 1 (L.map (ν · x)).sum := by
  have h0 (L : List J) : 0 ≤ (L.map (ν · x)).sum := by
    refine List.sum_nonneg fun r hr ↦ ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hr
    exact hν j x
  induction L with
  | nil => simp [height]
  | cons j L ih =>
    rw [height, coe_projIcc, ih, List.map_cons, List.sum_cons]
    have h1 := h0 L
    have h2 := hν j x
    rw [max_eq_right (le_min zero_le_one (add_nonneg (le_min zero_le_one h1) h2))]
    rcases le_total 1 (L.map (ν · x)).sum with h | h
    · rw [min_eq_left h, min_eq_left (by linarith), min_eq_left (by linarith)]
    · rw [min_eq_right h, add_comm]

theorem continuous_height (hν : ∀ j, Continuous (ν j)) (L : List J) :
    Continuous (height ν L) := by
  induction L with
  | nil => exact continuous_const
  | cons j L ih =>
    exact continuous_projIcc.comp ((continuous_subtype_val.comp ih).add (hν j))

theorem isShift_list (hp : Continuous p) (hν : ∀ j, Continuous (ν j)) (hν0 : ∀ j x, 0 ≤ ν j x)
    (hc : ∀ j, Monotone (c j)) (hc0 : ∀ j, c j 0 = 0) (hc1 : ∀ j, c j (m j + 1) = 1)
    (hτ : ∀ j, ∀ k ≤ m j, ∀ x ∈ tsupport (ν j), ∀ y, c j k ≤ y → y ≤ c j (k + 1) →
      (x, y) ∈ (τ j k).baseSet) (L : List J) :
    IsShift p 0 (height ν L) (shiftUp ν τ c m L) (shiftDown ν τ c m L) := by
  induction L with
  | nil => exact isShift_id _
  | cons j L ih =>
    have h := isShift_up (continuous_height hν L) (continuous_height hν (j :: L))
      hp (V := tsupport (ν j))
      (closure_mono fun x hx h ↦ hx (height_cons_of_eq_zero h).symm) (τ j) (hc j) (hc0 j)
      (hτ j) le_rfl
    have h1 : (fun x ↦ climb (c j) (height ν L x) (height ν (j :: L) x) (m j + 1)) =
        height ν (j :: L) := funext fun x ↦ by
      rw [climb_of_ge ((hc1 j).symm ▸ le_top)]
      exact sup_eq_right.2 (height_le_cons hν0 j L x)
    rw [h1] at h
    refine (ih.trans h).congr (fun e he ↦ ?_) fun e _ ↦ rfl
    change _ = up (τ j) (c j) (height ν L (p (shiftUp ν τ c m L e)).1)
      (height ν (j :: L) (p (shiftUp ν τ c m L e)).1) (m j + 1) (shiftUp ν τ c m L e)
    rw [ih.fst_eq e he]
    rfl

/-- The steps for the indices whose functions vanish at a point `x` do nothing over `x`. -/
theorem shiftUp_filter (h : ∀ L, IsShift p 0 (height ν L) (shiftUp ν τ c m L)
    (shiftDown ν τ c m L)) (L : List J) (q : J → Bool) {e : E} (he : e ∈ graphPart p 0)
    (hq : ∀ j, q j = false → ν j (p e).1 = 0) :
    shiftUp ν τ c m (L.filter q) e = shiftUp ν τ c m L e ∧
      height ν (L.filter q) (p e).1 = height ν L (p e).1 := by
  induction L with
  | nil => exact ⟨rfl, rfl⟩
  | cons j L ih =>
    by_cases hj : q j = true
    · rw [List.filter_cons_of_pos hj, shiftUp, shiftUp, height, height, ih.1, ih.2]
      exact ⟨rfl, rfl⟩
    · have hj0 := hq j (by simpa using hj)
      rw [List.filter_cons_of_neg hj, shiftUp, height_cons_of_eq_zero hj0, ih.1]
      refine ⟨(up_eq_self _ _ _ ?_).symm, ih.2⟩
      have h1 := (h L).mapsTo he
      rw [graphPart, mem_ofPred_eq, (h L).fst_eq e he] at h1
      exact h1

end Lists

/-- **The parts over the two ends of a cylinder.** For a locally trivial map `p : E → X × [0, 1]`
over a paracompact Hausdorff space `X` there are inverse homeomorphisms over `X` between the parts
of `E` over `X × 0` and `X × 1`. -/
theorem exists_isShift_zero_one [T2Space X] [ParacompactSpace X] (hp : Continuous p)
    (hloc : ∀ z, ∃ τ : Trivialization F p, z ∈ τ.baseSet) :
    ∃ f g : E → E, IsShift p 0 1 f g := by
  classical
  choose τ₀ hτ₀ using hloc
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun z ↦ (τ₀ z).baseSet)
    (fun z ↦ (τ₀ z).open_baseSet) fun z _ ↦ mem_iUnion.2 ⟨z, hτ₀ z⟩
  let : SMul Unit X := ⟨fun _ x ↦ x⟩
  obtain ⟨J, V, ν, m, a, -, -, -, hνV, -, -, htube⟩ :=
    exists_invariant_numerable_tube_refinement (Γ := Unit) ρ (fun z ↦ (τ₀ z).baseSet)
      (fun z ↦ (subset_tsupport _).trans (hρ z)) (fun _ _ _ _ ↦ rfl) 0
  let : LinearOrder J := IsWellOrder.linearOrder WellOrderingRel
  let ν' (j : J) (x : X) : ℝ := ν j x
  let c (j : J) (k : ℕ) : I := projIcc 0 1 zero_le_one ((k : ℝ) / (m j + 1))
  let τ (j : J) (k : ℕ) : Trivialization F p := τ₀ (a j (Fin.ofNat (m j + 1) k))
  have hcoe (j : J) {k : ℕ} (hk : k ≤ m j + 1) : (c j k : ℝ) = (k : ℝ) / (m j + 1) := by
    have h1 : (k : ℝ) ≤ m j + 1 := by exact_mod_cast hk
    have h2 : (0 : ℝ) < m j + 1 := by positivity
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one
      ⟨by positivity, (div_le_one h2).2 h1⟩)
  have hshift (L : List J) : IsShift p 0 (height ν' L) (shiftUp ν' τ c m L)
      (shiftDown ν' τ c m L) := by
    refine isShift_list hp (fun j ↦ (ν j).continuous) (fun j x ↦ ν.nonneg j x) (fun j ↦ ?_)
      (fun j ↦ ?_) (fun j ↦ ?_) (fun j k hk x hx y h1 h2 ↦ ?_) L
    · intro k l hkl
      refine monotone_projIcc _ (div_le_div_of_nonneg_right ?_ (by positivity))
      exact_mod_cast hkl
    · refine Subtype.ext ((hcoe j (Nat.zero_le _)).trans ?_)
      simp
    · refine Subtype.ext ((hcoe j le_rfl).trans ?_)
      push_cast
      exact div_self (by positivity)
    · have h1 : (c j k : ℝ) ≤ y := h1
      have h2 : (y : ℝ) ≤ c j (k + 1) := h2
      rw [hcoe j (by omega)] at h1 h2
      have hv : ((Fin.ofNat (m j + 1) k : Fin (m j + 1)) : ℕ) = k :=
        Nat.mod_eq_of_lt (by omega)
      refine htube j (Fin.ofNat (m j + 1) k) ⟨hνV j hx, ?_, ?_⟩
      · rw [hv]
        simpa using h1
      · rw [hv]
        push_cast at h2
        simpa using h2
  -- the indices whose functions do not vanish at a point
  let A (x : X) : Finset J := (ν.locallyFinite.point_finite x).toFinset
  have hA {x : X} {j : J} : j ∈ A x ↔ ν' j x ≠ 0 :=
    (ν.locallyFinite.point_finite x).mem_toFinset
  have hsort {x : X} {S : Finset J} (hS : A x ⊆ S) :
      (S.sort (· ≤ ·)).filter (fun j ↦ decide (ν' j x ≠ 0)) = (A x).sort (· ≤ ·) := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ((S.pairwise_sort _).filter _)
      ((A x).pairwise_sort _) ?_
    refine (List.perm_ext_iff_of_nodup ((S.sort_nodup _).filter _) ((A x).sort_nodup _)).2
      fun j ↦ ?_
    rw [List.mem_filter, Finset.mem_sort, Finset.mem_sort, decide_eq_true_iff, hA]
    exact ⟨And.right, fun h ↦ ⟨hS (hA.2 h), h⟩⟩
  have hheight {x : X} {S : Finset J} (hS : A x ⊆ S) :
      height ν' (S.sort (· ≤ ·)) x = 1 := by
    refine Subtype.ext ((coe_height (fun j x ↦ ν.nonneg j x) _ _).trans ?_)
    have h1 : ((S.sort (· ≤ ·)).map (ν' · x)).sum = 1 := by
      rw [((S.sort_perm_toList (· ≤ ·)).map _).sum_eq, Finset.sum_map_toList,
        ← ν.sum_eq_one (mem_univ x)]
      exact (finsum_eq_sum_of_support_subset _ fun j hj ↦ hS (hA.2 hj)).symm
    rw [h1, min_self]
    rfl
  let L (x : X) : List J := (A x).sort (· ≤ ·)
  have hup {e : E} (he : e ∈ graphPart p 0) {S : Finset J} (hS : A (p e).1 ⊆ S) :
      shiftUp ν' τ c m (L (p e).1) e = shiftUp ν' τ c m (S.sort (· ≤ ·)) e := by
    rw [← (shiftUp_filter hshift (S.sort (· ≤ ·)) (fun j ↦ decide (ν' j (p e).1 ≠ 0)) he
      fun j hj ↦ not_not.1 (of_decide_eq_false hj)).1, hsort hS]
  have hmem {e : E} (he : e ∈ graphPart p 1) {S : Finset J} (hS : A (p e).1 ⊆ S) :
      e ∈ graphPart p (height ν' (S.sort (· ≤ ·))) :=
    (show (p e).2 = 1 from he).trans (hheight hS).symm
  have hdown {e : E} (he : e ∈ graphPart p 1) {S : Finset J} (hS : A (p e).1 ⊆ S) :
      shiftDown ν' τ c m (L (p e).1) e = shiftDown ν' τ c m (S.sort (· ≤ ·)) e := by
    have h1 := hmem he hS
    have h2 := (hshift _).mapsTo_inv h1
    have h3 := (hshift _).fst_inv_eq e h1
    have h4 := (hup h2 (S := S) (by rwa [h3])).trans ((hshift _).right_inv e h1)
    rw [h3] at h4
    exact (congrArg (shiftDown ν' τ c m (L (p e).1)) h4).symm.trans ((hshift _).left_inv _ h2)
  have hnhds (e₀ : E) : ∃ W ∈ 𝓝 e₀, ∃ S : Finset J, ∀ e ∈ W, A (p e).1 ⊆ S := by
    obtain ⟨W, hW, hfin⟩ := ν.locallyFinite (p e₀).1
    refine ⟨(fun e ↦ (p e).1) ⁻¹' W, (continuous_fst.comp hp).continuousAt hW, hfin.toFinset,
      fun e he j hj ↦ hfin.mem_toFinset.2 ⟨(p e).1, hA.1 hj, he⟩⟩
  refine ⟨fun e ↦ shiftUp ν' τ c m (L (p e).1) e, fun e ↦ shiftDown ν' τ c m (L (p e).1) e,
    ⟨fun e he ↦ ?_, fun e he ↦ ?_, fun e he ↦ (hshift _).fst_eq e he,
      fun e he ↦ (hshift _).fst_inv_eq e (hmem he subset_rfl), fun e he ↦ ?_, fun e he ↦ ?_,
      fun e he ↦ ?_, fun e he ↦ ?_⟩⟩
  · have h1 := (hshift (L (p e).1)).mapsTo he
    have h2 := (hshift (L (p e).1)).fst_eq e he
    refine (show (p _).2 = height ν' _ (p _).1 from h1).trans ?_
    rw [h2]
    exact hheight subset_rfl
  · exact (hshift (L (p e).1)).mapsTo_inv (hmem he subset_rfl)
  · obtain ⟨W, hW, S, hS⟩ := hnhds e
    refine ((hshift (S.sort (· ≤ ·))).continuousOn e he).congr_of_eventuallyEq ?_
      (hup he (hS e (mem_of_mem_nhds hW)))
    filter_upwards [mem_nhdsWithin_of_mem_nhds hW, self_mem_nhdsWithin] with e' h1 h2
    exact hup h2 (hS e' h1)
  · obtain ⟨W, hW, S, hS⟩ := hnhds e
    have h3 : ContinuousWithinAt (shiftDown ν' τ c m (S.sort (· ≤ ·))) (graphPart p 1 ∩ W) e :=
      ((hshift (S.sort (· ≤ ·))).continuousOn_inv e
        (hmem he (hS e (mem_of_mem_nhds hW)))).mono fun e' h ↦ hmem h.1 (hS e' h.2)
    refine ((continuousWithinAt_inter hW).1 h3).congr_of_eventuallyEq ?_
      (hdown he (hS e (mem_of_mem_nhds hW)))
    filter_upwards [mem_nhdsWithin_of_mem_nhds hW, self_mem_nhdsWithin] with e' h1 h2
    exact hdown h2 (hS e' h1)
  · have h2 := (hshift (L (p e).1)).fst_eq e he
    change shiftDown ν' τ c m (L (p (shiftUp ν' τ c m (L (p e).1) e)).1) _ = e
    rw [h2]
    exact (hshift _).left_inv e he
  · have h2 := (hshift (L (p e).1)).fst_inv_eq e (hmem he subset_rfl)
    change shiftUp ν' τ c m (L (p (shiftDown ν' τ c m (L (p e).1) e)).1) _ = e
    rw [h2]
    exact (hshift _).right_inv e (hmem he subset_rfl)

end BundleShift

open BundleShift

variable {X E F B : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace F]
  [TopologicalSpace B]

/-- **Bundles over a cylinder.** For a locally trivial map `p : E → X × [0, 1]` with `X`
paracompact Hausdorff, the parts of `E` over `X × 0` and over `X × 1` are homeomorphic over `X`. -/
theorem exists_homeomorph_bottom_top [T2Space X] [ParacompactSpace X] {p : E → X × I}
    (hp : Continuous p) (hloc : ∀ z, ∃ τ : Trivialization F p, z ∈ τ.baseSet) :
    ∃ h : {e // (p e).2 = 0} ≃ₜ {e // (p e).2 = 1}, ∀ e, (p (h e)).1 = (p e).1 := by
  obtain ⟨f, g, h⟩ := exists_isShift_zero_one hp hloc
  exact ⟨{ toFun := h.mapsTo.restrict
           invFun := h.mapsTo_inv.restrict
           left_inv e := Subtype.ext (h.left_inv e e.2)
           right_inv e := Subtype.ext (h.right_inv e e.2)
           continuous_toFun := h.continuousOn.mapsToRestrict h.mapsTo
           continuous_invFun := h.continuousOn_inv.mapsToRestrict h.mapsTo_inv },
    fun e ↦ h.fst_eq e e.2⟩

open Classical in
/-- A trivialization of a map gives a trivialization of its pullback. -/
def inducedTrivialization {p : E → B} (τ : Trivialization F p) {f : X → B} (hf : Continuous f)
    {x₀ : X} (hx₀ : f x₀ ∈ τ.baseSet) :
    Trivialization F (InducedBundle.proj : InducedBundle p f → X) where
  toFun z := (z.1.1, (τ z.1.2).2)
  invFun z := if h : f z.1 ∈ τ.baseSet then
    ⟨(z.1, τ.toOpenPartialHomeomorph.symm (f z.1, z.2)), (τ.proj_symm_apply' h).symm⟩ else
    ⟨(x₀, τ.toOpenPartialHomeomorph.symm (f x₀, z.2)), (τ.proj_symm_apply' hx₀).symm⟩
  source := InducedBundle.proj ⁻¹' (f ⁻¹' τ.baseSet)
  target := (f ⁻¹' τ.baseSet) ×ˢ univ
  map_source' z hz := ⟨hz, trivial⟩
  map_target' z hz := by
    rw [dite_eq_left (show f z.1 ∈ τ.baseSet from hz.1)]
    exact hz.1
  left_inv' z hz := by
    have hz : f z.1.1 ∈ τ.baseSet := hz
    refine (dite_eq_left hz).trans (Subtype.ext (Prod.ext rfl ?_))
    have h1 : f z.1.1 = p z.1.2 := z.2
    change τ.toOpenPartialHomeomorph.symm (f z.1.1, (τ z.1.2).2) = z.1.2
    rw [h1]
    exact τ.symm_apply_mk_proj (τ.mem_source.2 (h1 ▸ hz))
  right_inv' z hz := by
    have hz : f z.1 ∈ τ.baseSet := hz.1
    rw [dite_eq_left hz]
    exact congrArg (fun q : B × F ↦ (z.1, q.2)) (τ.apply_symm_apply' (x := z.2) hz)
  open_source := (τ.open_baseSet.preimage hf).preimage InducedBundle.continuous_proj
  open_target := (τ.open_baseSet.preimage hf).prod isOpen_univ
  continuousOn_toFun := by
    refine InducedBundle.continuous_proj.continuousOn.prodMk ?_
    have h1 : ContinuousOn (fun z : InducedBundle p f ↦ τ z.toTotal)
        (InducedBundle.proj ⁻¹' (f ⁻¹' τ.baseSet)) :=
      ContinuousOn.comp (g := τ) τ.toOpenPartialHomeomorph.continuousOn
        InducedBundle.continuous_toTotal.continuousOn fun z (hz : f z.proj ∈ τ.baseSet) ↦
          τ.mem_source.2 (z.proj_eq ▸ hz)
    exact continuous_snd.comp_continuousOn h1
  continuousOn_invFun := by
    refine (IsInducing.subtypeVal (t := {z : X × E | f z.1 = p z.2})).continuousOn_iff.2 ?_
    have h1 : ContinuousOn (fun z : X × F ↦
        (z.1, τ.toOpenPartialHomeomorph.symm (f z.1, z.2))) ((f ⁻¹' τ.baseSet) ×ˢ univ) := by
      refine continuous_fst.continuousOn.prodMk
        (τ.toOpenPartialHomeomorph.continuousOn_symm.comp (by fun_prop) fun z hz ↦ ?_)
      exact τ.mem_target.2 hz.1
    refine h1.congr fun z hz ↦ ?_
    exact congrArg Subtype.val (dite_eq_left (show f z.1 ∈ τ.baseSet from hz.1))
  baseSet := f ⁻¹' τ.baseSet
  open_baseSet := τ.open_baseSet.preimage hf
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- The part over one end of the pullback along a homotopy. -/
def inducedBundleSlice (p : E → B) (K : C(X × I, B)) (t : I) (f : X → B)
    (h : ∀ x, K (x, t) = f x) :
    {z : InducedBundle p K // z.proj.2 = t} ≃ₜ InducedBundle p f where
  toFun z := ⟨(z.1.1.1.1, z.1.1.2), by
    have h1 : K z.1.1.1 = p z.1.1.2 := z.1.2
    have h2 : z.1.1.1 = (z.1.1.1.1, t) := Prod.ext rfl z.2
    exact (h _).symm.trans ((congrArg K h2).symm.trans h1)⟩
  invFun z := ⟨⟨((z.1.1, t), z.1.2), (h _).trans z.2⟩, rfl⟩
  left_inv z := Subtype.ext (Subtype.ext (Prod.ext (Prod.ext rfl z.2.symm) rfl))
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **Homotopic maps give isomorphic pullbacks.** Let `p : E → B` be a locally trivial map with
fibre `F`, and let `f₀, f₁ : X → B` be homotopic maps on a paracompact Hausdorff space. The
pullbacks of `p` along `f₀` and `f₁` are homeomorphic over `X`. -/
theorem exists_homeomorph_inducedBundle_of_homotopic [T2Space X] [ParacompactSpace X] {p : E → B}
    (hloc : ∀ b, ∃ τ : Trivialization F p, b ∈ τ.baseSet) {f₀ f₁ : C(X, B)} (H : f₀.Homotopic f₁) :
    ∃ h : InducedBundle p f₀ ≃ₜ InducedBundle p f₁, ∀ z, (h z).proj = z.proj := by
  obtain ⟨H⟩ := H
  let K : C(X × I, B) := ⟨fun z ↦ H (z.2, z.1), H.continuous.comp continuous_swap⟩
  obtain ⟨h, hh⟩ := exists_homeomorph_bottom_top (F := F)
    (InducedBundle.continuous_proj (p := p) (f := K)) fun z ↦ by
      obtain ⟨τ, hτ⟩ := hloc (K z)
      exact ⟨inducedTrivialization τ K.continuous hτ, hτ⟩
  let e₀ := inducedBundleSlice p K 0 f₀ fun x ↦ H.apply_zero x
  let e₁ := inducedBundleSlice p K 1 f₁ fun x ↦ H.apply_one x
  exact ⟨(e₀.symm.trans h).trans e₁, fun z ↦ hh (e₀.symm z)⟩

/-- **Bundles over contractible spaces are trivial.** A locally trivial map with fibre `F` over a
contractible paracompact Hausdorff space is isomorphic to the projection of the product with `F`. -/
theorem exists_homeomorph_prod_of_contractibleSpace [T2Space B] [ParacompactSpace B]
    [ContractibleSpace B] {p : E → B} (hp : Continuous p)
    (hloc : ∀ b, ∃ τ : Trivialization F p, b ∈ τ.baseSet) :
    ∃ h : E ≃ₜ B × F, ∀ e, (h e).1 = p e := by
  obtain ⟨b₀, hb₀⟩ := id_nullhomotopic B
  obtain ⟨h, hh⟩ := exists_homeomorph_inducedBundle_of_homotopic hloc hb₀
  obtain ⟨τ, hτ⟩ := hloc b₀
  let e₀ : E ≃ₜ InducedBundle p (ContinuousMap.id B) :=
    { toFun e := ⟨(p e, e), rfl⟩
      invFun z := z.1.2
      left_inv _ := rfl
      right_inv z := Subtype.ext (Prod.ext z.2.symm rfl)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e₁ : InducedBundle p (ContinuousMap.const B b₀) ≃ₜ B × (p ⁻¹' {b₀}) :=
    { toFun z := (z.1.1, ⟨z.1.2, z.2.symm⟩)
      invFun z := ⟨(z.1, z.2.1), z.2.2.symm⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨((e₀.trans h).trans e₁).trans
    ((Homeomorph.refl B).prodCongr (τ.preimageSingletonHomeomorph hτ)), fun e ↦ hh (e₀ e)⟩

end TopComb
