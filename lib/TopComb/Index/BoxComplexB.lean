module

public import TopComb.Index.JoinAction
public import TopComb.Index.JoinValues
public import TopComb.Index.Relations
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# The box complex `B(G)` and the chromatic number

The box complex `B(G)` of a graph `G` (Definition 5.9.1 of J. Matoušek, *Using the Borsuk–Ulam
Theorem*, p. 129) is the simplicial `ℤ₂`-complex on two copies of the vertex set whose faces are
the sets `A₁ ⊎ A₂` with `G[A₁, A₂]` complete and `CN(A₁) ≠ ∅ ≠ CN(A₂)`, where `CN(A)` is the set
of common neighbors of `A`; `ℤ₂` exchanges the two copies. Simplicial complexes here contain every
vertex, so `B(G)` lives on two copies of the non-isolated vertices (`TopComb.Lovasz.Vert G`), which
are its vertices in the book as well. This box complex is not the complex `B₀(G)` of
`TopComb.BoxComplex.graph`, which allows either shore without a common neighbor.

* `TopComb.Lovasz.boxComplex G`, with the exchange of the two copies as a simplicial action of
  `ℤˣ` and the induced action on its realization;
* `TopComb.Lovasz.boxEquivariantMap`: a graph homomorphism `f : G → H` induces the equivariant map
  `B(f) : |B(G)| → |B(H)|` (p. 129); hence `ind B(G) ≤ ind B(H)` (`ind_boxComplex_le_of_hom`);
* `TopComb.Lovasz.succ_ind_boxComplex_top_add_one_le`: `ind B(Kₘ) ≤ m - 2` for `m ≥ 1`
  (Lemma 5.9.2), through the odd map `x ↦ (x(v,1) - x(v,2))_v` composed with the projection to the
  hyperplane of sum zero;
* `TopComb.Lovasz.succ_ind_boxComplex_add_one_le_chromaticNumber`: `χ(G) ≥ ind B(G) + 2` for
  graphs with a vertex (Theorem 5.9.3), with `ind ∅ = -1`;
* `TopComb.Lovasz.isEmpty_hom_of_ind_lt`: if `ind B(G) > ind B(H)`, there is no homomorphism
  `G → H` (Theorem 5.9.3).

Indices take values in `WithBot ℕ∞` (`⊥` for `-1`); the inequalities are stated with
`WithBot.succ`, which sends `-1` to `0`.
-/

@[expose] public section

noncomputable section

open Finset AbstractSimplicialComplex

namespace TopComb.Lovasz

/-! ### Two copies of a vertex type -/

/-- Two copies `W × [2]` of a type, `(v, 1)` as `Sum.inl v` and `(v, 2)` as `Sum.inr v`, with the
exchange of the copies as the action of `-1 : ℤˣ`. -/
def Shores (W : Type*) : Type _ := W ⊕ W

namespace Shores

variable {W : Type*}

instance [DecidableEq W] : DecidableEq (Shores W) := inferInstanceAs (DecidableEq (W ⊕ W))

instance [Fintype W] : Fintype (Shores W) := inferInstanceAs (Fintype (W ⊕ W))

/-- The vertex `(v, 1)`. -/
def inl (v : W) : Shores W := Sum.inl v

/-- The vertex `(v, 2)`. -/
def inr (v : W) : Shores W := Sum.inr v

/-- The exchange of the two copies. -/
def swap : Shores W → Shores W := Sum.swap

theorem swap_involutive : Function.Involutive (swap (W := W)) := Sum.swap_swap

theorem swap_injective : Function.Injective (swap (W := W)) := swap_involutive.injective

@[simp] theorem swap_inl (v : W) : swap (inl v) = inr v := rfl

@[simp] theorem swap_inr (v : W) : swap (inr v) = inl v := rfl

/-- Every vertex is `(v, 1)` or `(v, 2)`. -/
@[elab_as_elim]
theorem rec' {motive : Shores W → Prop} (hl : ∀ v, motive (inl v)) (hr : ∀ v, motive (inr v))
    (x : Shores W) : motive x := by
  rcases x with v | v
  · exact hl v
  · exact hr v

instance : MulAction ℤˣ (Shores W) := Z2.ofInvolution swap swap_involutive

theorem neg_one_smul (x : Shores W) : (-1 : ℤˣ) • x = swap x :=
  Z2.ofInvolution_neg_one_smul swap_involutive x

/-- The first shore `A₁` of a set of vertices. -/
def left (s : Finset (Shores W)) : Finset W := Finset.toLeft s

/-- The second shore `A₂` of a set of vertices. -/
def right (s : Finset (Shores W)) : Finset W := Finset.toRight s

@[simp] theorem mem_left {s : Finset (Shores W)} {v : W} : v ∈ left s ↔ inl v ∈ s :=
  Finset.mem_toLeft

@[simp] theorem mem_right {s : Finset (Shores W)} {v : W} : v ∈ right s ↔ inr v ∈ s :=
  Finset.mem_toRight

theorem left_mono {s t : Finset (Shores W)} (h : t ⊆ s) : left t ⊆ left s :=
  fun _ hv => mem_left.2 (h (mem_left.1 hv))

theorem right_mono {s t : Finset (Shores W)} (h : t ⊆ s) : right t ⊆ right s :=
  fun _ hv => mem_right.2 (h (mem_right.1 hv))

/-- The set `A₁ ⊎ A₂` of vertices with shores `A₁` and `A₂`. -/
def mk (A B : Finset W) : Finset (Shores W) := A.disjSum B

@[simp] theorem left_mk (A B : Finset W) : left (mk A B) = A := Finset.toLeft_disjSum

@[simp] theorem right_mk (A B : Finset W) : right (mk A B) = B := Finset.toRight_disjSum

theorem mk_subset_mk {A A' B B' : Finset W} (hA : A ⊆ A') (hB : B ⊆ B') : mk A B ⊆ mk A' B' :=
  Finset.disjSum_mono hA hB

theorem mk_nonempty_of_right {A B : Finset W} (hB : B.Nonempty) : (mk A B).Nonempty :=
  let ⟨b, hb⟩ := hB
  ⟨inr b, Finset.inr_mem_disjSum.2 hb⟩

variable [DecidableEq W]

theorem image_swap_mk (A B : Finset W) : (mk A B).image swap = mk B A := by
  ext x
  induction x using Shores.rec' with
  | hl v =>
    simp only [Finset.mem_image]
    refine ⟨fun ⟨y, hy, hyx⟩ => ?_, fun h => ⟨inr v, ?_, rfl⟩⟩
    · rw [← swap_involutive y, hyx] at hy
      exact Finset.inl_mem_disjSum.2 (Finset.inr_mem_disjSum.1 hy)
    · exact Finset.inr_mem_disjSum.2 (Finset.inl_mem_disjSum.1 h)
  | hr v =>
    simp only [Finset.mem_image]
    refine ⟨fun ⟨y, hy, hyx⟩ => ?_, fun h => ⟨inl v, ?_, rfl⟩⟩
    · rw [← swap_involutive y, hyx] at hy
      exact Finset.inr_mem_disjSum.2 (Finset.inl_mem_disjSum.1 hy)
    · exact Finset.inl_mem_disjSum.2 (Finset.inr_mem_disjSum.1 h)

@[simp] theorem left_image_swap (s : Finset (Shores W)) : left (s.image swap) = right s := by
  ext v
  simp only [mem_left, mem_right, Finset.mem_image]
  refine ⟨?_, fun h => ⟨inr v, h, rfl⟩⟩
  rintro ⟨x, hx, hxv⟩
  rwa [← swap_involutive x, hxv] at hx

@[simp] theorem right_image_swap (s : Finset (Shores W)) : right (s.image swap) = left s := by
  ext v
  simp only [mem_left, mem_right, Finset.mem_image]
  refine ⟨?_, fun h => ⟨inl v, h, rfl⟩⟩
  rintro ⟨x, hx, hxv⟩
  rwa [← swap_involutive x, hxv] at hx

theorem map_smul_eq (g : ℤˣ) (s : Finset (Shores W)) :
    s.map ⟨(g • ·), MulAction.injective g⟩ = s ∨
      s.map ⟨(g • ·), MulAction.injective g⟩ = s.image swap := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · left
    ext x
    simp
  · right
    rw [Finset.map_eq_image]
    exact Finset.image_congr fun x _ => neg_one_smul x

end Shores

/-! ### The box complex -/

variable {V : Type*} (G : SimpleGraph V)

/-- The non-isolated vertices of `G`. -/
abbrev Vert : Type _ := {v : V // ∃ w, G.Adj v w}

open Shores

/-- The **box complex** `B(G)` (Definition 5.9.1 of J. Matoušek, *Using the Borsuk–Ulam
Theorem*): the sets `A₁ ⊎ A₂` of vertices with `G[A₁, A₂]` complete and with a common neighbor of
`A₁` and one of `A₂` (the shores are then disjoint, `disjoint_left_right`). Its vertices are two
copies of the non-isolated vertices. -/
def boxComplex : AbstractSimplicialComplex (Shores (Vert G)) where
  faces := {s | s.Nonempty ∧ (∀ a ∈ left s, ∀ b ∈ right s, G.Adj a b) ∧
    (∃ v, ∀ a ∈ left s, G.Adj a v) ∧ (∃ v, ∀ b ∈ right s, G.Adj b v)}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hadj, ⟨v, hv⟩, ⟨w, hw⟩⟩
    refine ⟨hs, fun t hts ht => ⟨ht, fun a ha b hb => hadj a (left_mono hts ha) b
      (right_mono hts hb), ⟨v, fun a ha => hv a (left_mono hts ha)⟩,
      ⟨w, fun b hb => hw b (right_mono hts hb)⟩⟩⟩
  singleton_mem := by
    intro x
    induction x using Shores.rec' with
    | hl a =>
      obtain ⟨w, hw⟩ := a.2
      refine ⟨Finset.singleton_nonempty _, fun b hb c hc => ?_, ⟨w, fun b hb => ?_⟩,
        ⟨w, fun c hc => ?_⟩⟩
      · exact absurd (Finset.mem_singleton.1 (mem_right.1 hc)) Sum.inr_ne_inl
      · simp only [mem_left, Finset.mem_singleton] at hb
        cases (Sum.inl.inj hb : b = a)
        exact hw
      · exact absurd (Finset.mem_singleton.1 (mem_right.1 hc)) Sum.inr_ne_inl
    | hr a =>
      obtain ⟨w, hw⟩ := a.2
      refine ⟨Finset.singleton_nonempty _, fun b hb c hc => ?_, ⟨w, fun b hb => ?_⟩,
        ⟨w, fun c hc => ?_⟩⟩
      · exact absurd (Finset.mem_singleton.1 (mem_left.1 hb)) Sum.inl_ne_inr
      · exact absurd (Finset.mem_singleton.1 (mem_left.1 hb)) Sum.inl_ne_inr
      · simp only [mem_right, Finset.mem_singleton] at hc
        cases (Sum.inr.inj hc : c = a)
        exact hw

variable {G}

theorem mem_boxComplex {s : Finset (Shores (Vert G))} :
    s ∈ boxComplex G ↔ s.Nonempty ∧ (∀ a ∈ left s, ∀ b ∈ right s, G.Adj a b) ∧
      (∃ v, ∀ a ∈ left s, G.Adj a v) ∧ (∃ v, ∀ b ∈ right s, G.Adj b v) :=
  Iff.rfl

/-- The two shores of a face are disjoint. -/
theorem disjoint_left_right {s : Finset (Shores (Vert G))} (hs : s ∈ boxComplex G) :
    Disjoint (left s) (right s) :=
  Finset.disjoint_left.2 fun a ha hb => G.loopless.irrefl _ (hs.2.1 a ha a hb)

theorem image_swap_mem_boxComplex [DecidableEq V] {s : Finset (Shores (Vert G))}
    (hs : s ∈ boxComplex G) :
    s.image swap ∈ boxComplex G := by
  classical
  obtain ⟨hne, hadj, hl, hr⟩ := hs
  refine ⟨hne.image _, ?_, ?_, ?_⟩ <;> simp only [left_image_swap, right_image_swap]
  · exact fun a ha b hb => (hadj b hb a ha).symm
  · exact hr
  · exact hl

variable (G)

/-- The exchange of the two copies is a simplicial action of `ℤˣ` on `B(G)`. -/
instance : (boxComplex G).IsSimplicialAction ℤˣ where
  smul_mem g s hs := by
    classical
    rcases map_smul_eq g s with h | h <;> rw [h]
    · exact hs
    · exact image_swap_mem_boxComplex hs

instance : MulAction ℤˣ (boxComplex G).Realization := (boxComplex G).realizationMulAction ℤˣ

instance : ContinuousConstSMul ℤˣ (boxComplex G).Realization :=
  (boxComplex G).continuousConstSMul_realization ℤˣ

variable {G}

theorem boxComplex_smul_val (g : ℤˣ) (x : (boxComplex G).Realization) :
    (g • x).1 = Finsupp.mapDomain (g • ·) x.1 :=
  (boxComplex G).realizationMulAction_smul_val g x

theorem boxComplex_neg_one_smul_apply (x : (boxComplex G).Realization) (v : Shores (Vert G)) :
    ((-1 : ℤˣ) • x).1 v = x.1 (swap v) := by
  rw [boxComplex_smul_val]
  conv_lhs => rw [← swap_involutive v]
  rw [show ((-1 : ℤˣ) • · : Shores (Vert G) → Shores (Vert G)) = swap from
    funext neg_one_smul]
  exact Finsupp.mapDomain_apply_of_injective swap_injective _ _

/-! ### Functoriality -/

variable {W : Type*} {H : SimpleGraph W}

/-- A homomorphism maps non-isolated vertices to non-isolated vertices. -/
def vertMap (f : G →g H) (v : Vert G) : Vert H :=
  ⟨f v, v.2.elim fun w hw => ⟨f w, f.map_adj hw⟩⟩

/-- The map `B(f)` on vertices: `(v, j) ↦ (f(v), j)`. -/
def shoresMap (f : G →g H) : Shores (Vert G) → Shores (Vert H) :=
  Sum.map (vertMap f) (vertMap f)

theorem shoresMap_swap (f : G →g H) (x : Shores (Vert G)) :
    shoresMap f (swap x) = swap (shoresMap f x) := by
  rcases x with v | v <;> rfl

theorem left_image_shoresMap [DecidableEq W] (f : G →g H) (s : Finset (Shores (Vert G))) :
    left (s.image (shoresMap f)) = (left s).image (vertMap f) := by
  ext v
  simp only [mem_left, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, hxv⟩
    rcases x with u | u
    · exact ⟨u, hx, Sum.inl.inj hxv⟩
    · exact absurd hxv Sum.inr_ne_inl
  · rintro ⟨u, hu, rfl⟩
    exact ⟨inl u, hu, rfl⟩

theorem right_image_shoresMap [DecidableEq W] (f : G →g H) (s : Finset (Shores (Vert G))) :
    right (s.image (shoresMap f)) = (right s).image (vertMap f) := by
  ext v
  simp only [mem_right, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, hxv⟩
    rcases x with u | u
    · exact absurd hxv Sum.inl_ne_inr
    · exact ⟨u, hx, Sum.inr.inj hxv⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨inr u, hu, rfl⟩

/-- A graph homomorphism `f : G → H` induces the simplicial map `B(f) : B(G) → B(H)`. -/
def boxMap [DecidableEq W] (f : G →g H) :
    PreAbstractSimplicialComplex.SimplicialMap (boxComplex G).toPreAbstractSimplicialComplex
      (boxComplex H).toPreAbstractSimplicialComplex where
  toFun := shoresMap f
  map_face' := by
    rintro s ⟨hne, hadj, ⟨v, hv⟩, ⟨w, hw⟩⟩
    refine ⟨hne.image _, ?_, ⟨f v, ?_⟩, ⟨f w, ?_⟩⟩ <;>
      simp only [left_image_shoresMap, right_image_shoresMap, Finset.mem_image]
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact f.map_adj (hadj a ha b hb)
    · rintro _ ⟨a, ha, rfl⟩
      exact f.map_adj (hv a ha)
    · rintro _ ⟨b, hb, rfl⟩
      exact f.map_adj (hw b hb)

theorem boxMap_smul [DecidableEq W] (f : G →g H) (g : ℤˣ) (x : Shores (Vert G)) :
    boxMap f (g • x) = g • boxMap f x := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · simp
  · rw [Shores.neg_one_smul, Shores.neg_one_smul]
    exact shoresMap_swap f x

/-- **Functoriality of the box complex** (p. 129): a graph homomorphism `f : G → H` induces the
equivariant map `|B(f)| : |B(G)| → |B(H)|`. -/
def boxEquivariantMap (f : G →g H) :
    EquivariantMap ℤˣ (boxComplex G).Realization (boxComplex H).Realization :=
  letI := Classical.decEq W
  { toContinuousMap := (boxMap f).realizationMap
    map_smul' := fun g x => by
      apply Subtype.ext
      rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, boxComplex_smul_val,
        boxComplex_smul_val, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
        ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      congr 1
      exact funext fun x => boxMap_smul f g x }

/-- `ind B(G) ≤ ind B(H)` if there is a homomorphism `G → H`. -/
theorem ind_boxComplex_le_of_hom (f : G →g H) :
    Z2.ind (boxComplex G).Realization ≤ Z2.ind (boxComplex H).Realization :=
  Z2.ind_le_of_equivariantMap (boxEquivariantMap f)

/-- **Theorem 5.9.3, second part**: if `ind B(G) > ind B(H)`, there is no homomorphism
`G → H`. -/
theorem isEmpty_hom_of_ind_lt
    (h : Z2.ind (boxComplex H).Realization < Z2.ind (boxComplex G).Realization) :
    IsEmpty (G →g H) :=
  ⟨fun f => (ind_boxComplex_le_of_hom f).not_gt h⟩

/-! ### The box complex of a complete graph -/

/-- A complex on an empty vertex type has an empty realization. -/
theorem isEmpty_realization_of_isEmpty {ι : Type*} [IsEmpty ι] (K : AbstractSimplicialComplex ι) :
    IsEmpty K.Realization :=
  ⟨fun x => by
    obtain ⟨v, -⟩ := (K.isRelLowerSet_faces (support_mem K x)).1
    exact isEmptyElim v⟩

theorem top_vert (d : ℕ) (v : Fin (d + 2)) : ∃ w, (⊤ : SimpleGraph (Fin (d + 2))).Adj v w := by
  obtain ⟨w, hw⟩ := exists_ne v
  exact ⟨w, hw.symm⟩

/-- **The index of `B(K_{d+2})` is at most `d`** (Lemma 5.9.2). The coordinates
`y(v) = x(v, 1) - x(v, 2)` change sign under the action, and their differences from the last one
vanish only if `y` is constant, which no point of `|B(K_{d+2})|` allows: a positive (negative)
constant puts every vertex on the first (second) shore, which then has no common neighbor, and
zero forces disjoint shores to be empty. -/
theorem indexLE_boxComplex_top (d : ℕ) :
    Z2.IndexLE (boxComplex (⊤ : SimpleGraph (Fin (d + 2)))).Realization d := by
  classical
  set K := boxComplex (⊤ : SimpleGraph (Fin (d + 2)))
  let vt (v : Fin (d + 2)) : Vert (⊤ : SimpleGraph (Fin (d + 2))) := ⟨v, top_vert d v⟩
  let y (v : Fin (d + 2)) (x : K.Realization) : ℝ := x.1 (inl (vt v)) - x.1 (inr (vt v))
  let u (k : Fin (d + 1)) (x : K.Realization) : ℝ := y k.castSucc x - y (Fin.last _) x
  have hcoord (i : Shores (Vert (⊤ : SimpleGraph (Fin (d + 2))))) :
      Continuous fun x : K.Realization => x.1 i :=
    (continuous_apply i).comp K.continuous_realization_coe
  have hy (v : Fin (d + 2)) (x : K.Realization) : y v ((-1 : ℤˣ) • x) = -y v x := by
    simp only [y]
    rw [boxComplex_neg_one_smul_apply, boxComplex_neg_one_smul_apply, swap_inl, swap_inr]
    ring
  refine indexLE_of_coordinates u (fun k => ?_) (fun k x => ?_) (fun x => ?_)
  · exact ((hcoord _).sub (hcoord _)).sub ((hcoord _).sub (hcoord _))
  · simp only [u, hy]
    ring
  · by_contra! hu
    set c := y (Fin.last _) x
    have hconst (v : Fin (d + 2)) : y v x = c := by
      induction v using Fin.lastCases with
      | last => rfl
      | cast k => have := hu k; simp only [u] at this; linarith
    have hface := support_mem K x
    have hnn (i) : 0 ≤ x.1 i := Realization.nonneg K x i
    rcases lt_trichotomy c 0 with hc | hc | hc
    · -- every vertex lies on the second shore
      obtain ⟨w, hw⟩ := hface.2.2.2
      refine (⊤ : SimpleGraph (Fin (d + 2))).loopless.irrefl w (hw (vt w) (mem_right.2 ?_))
      have h1 := hconst w
      have h2 := hnn (inl (vt w))
      simp only [y] at h1
      exact Finsupp.mem_support_iff.2 (by linarith)
    · -- the two coordinates of every vertex agree, so they vanish
      have hzero (v : Fin (d + 2)) : x.1 (inl (vt v)) = 0 ∧ x.1 (inr (vt v)) = 0 := by
        have h1 := hconst v
        simp only [y] at h1
        by_contra h
        have hl : x.1 (inl (vt v)) ≠ 0 := fun h0 => h ⟨h0, by linarith⟩
        have hr : x.1 (inr (vt v)) ≠ 0 := fun h0 => hl (by linarith)
        exact (⊤ : SimpleGraph (Fin (d + 2))).loopless.irrefl v
          (hface.2.1 (vt v) (mem_left.2 (Finsupp.mem_support_iff.2 hl)) (vt v)
            (mem_right.2 (Finsupp.mem_support_iff.2 hr)))
      have hx : x.1 = 0 := by
        ext i
        induction i using Shores.rec' with
        | hl v => exact (hzero v).1
        | hr v => exact (hzero v).2
      have := Realization.sum_eq_one K x
      rw [hx, Finsupp.sum_zero_index] at this
      exact zero_ne_one this
    · -- every vertex lies on the first shore
      obtain ⟨w, hw⟩ := hface.2.2.1
      refine (⊤ : SimpleGraph (Fin (d + 2))).loopless.irrefl w (hw (vt w) (mem_left.2 ?_))
      have h1 := hconst w
      have h2 := hnn (inr (vt w))
      simp only [y] at h1
      exact Finsupp.mem_support_iff.2 (by linarith)

/-- **Lemma 5.9.2**: `ind B(Kₘ) ≤ m - 2` for `m ≥ 1`, in the form `(ind B(Kₘ) + 1) + 1 ≤ m`; for
`m = 1` the complex is empty and has index `-1`. -/
theorem succ_ind_boxComplex_top_add_one_le {m : ℕ} (hm : 1 ≤ m) :
    WithBot.succ (Z2.ind (boxComplex (⊤ : SimpleGraph (Fin m))).Realization) + 1 ≤ m := by
  obtain ⟨d, rfl⟩ | rfl : (∃ d, m = d + 2) ∨ m = 1 := by
    rcases m with _ | _ | d
    · omega
    · exact Or.inr rfl
    · exact Or.inl ⟨d, rfl⟩
  · have h := Z2.ind_le_iff.2 (indexLE_boxComplex_top d)
    have h' := Z2.withBotSucc_le_natCast_succ_iff.2 h
    calc WithBot.succ (Z2.ind (boxComplex (⊤ : SimpleGraph (Fin (d + 2)))).Realization) + 1
        ≤ ((d + 1 : ℕ) : ℕ∞) + 1 := add_le_add_left h' 1
      _ = ((d + 2 : ℕ) : ℕ∞) := by push_cast; ring
  · have : IsEmpty (Vert (⊤ : SimpleGraph (Fin 1))) :=
      ⟨fun v => by obtain ⟨w, hw⟩ := v.2; exact hw.ne (Subsingleton.elim _ _)⟩
    have : IsEmpty (Shores (Vert (⊤ : SimpleGraph (Fin 1)))) :=
      inferInstanceAs (IsEmpty (_ ⊕ _))
    have := isEmpty_realization_of_isEmpty (boxComplex (⊤ : SimpleGraph (Fin 1)))
    rw [Z2.ind_eq_bot_iff.2 this, WithBot.succ_bot]
    simp

/-- **Theorem 5.9.3**: `χ(G) ≥ ind B(G) + 2` for a graph with at least one vertex, in the form
`(ind B(G) + 1) + 1 ≤ χ(G)`, with `ind ∅ = -1`. A proper colouring with `m` colours is a
homomorphism `G → Kₘ`, and `ind B(Kₘ) ≤ m - 2` (Lemma 5.9.2). -/
theorem succ_ind_boxComplex_add_one_le_chromaticNumber [Nonempty V] :
    WithBot.succ (Z2.ind (boxComplex G).Realization) + 1 ≤ G.chromaticNumber := by
  rw [SimpleGraph.chromaticNumber]
  refine le_iInf₂ fun m (hm : G.Colorable m) => ?_
  obtain ⟨c⟩ := hm
  have h1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h0 => by
    subst h0
    exact (c (Classical.arbitrary V)).elim0
  calc WithBot.succ (Z2.ind (boxComplex G).Realization) + 1
      ≤ WithBot.succ (Z2.ind (boxComplex (⊤ : SimpleGraph (Fin m))).Realization) + 1 :=
        add_le_add_left (WithBot.succ_le_succ (ind_boxComplex_le_of_hom c)) 1
    _ ≤ m := succ_ind_boxComplex_top_add_one_le h1

end TopComb.Lovasz
