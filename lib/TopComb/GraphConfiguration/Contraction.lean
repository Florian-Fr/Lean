module

public import Mathlib.Topology.Homotopy.Contractible
public import TopComb.GraphConfiguration.Pattern

/-!
# Contractions of sets of configurations on a graph

Let `S` be a nonempty subset of the star of a pattern `p`. A contraction of `S` is given in two
steps. First the resting points are moved to their vertices along the edges
(`TopComb.Multigraph.pull`). Then the points on the edges are moved to given positions, along
straight lines in the parameters of the edges, where the speed depends on the point
(`TopComb.Multigraph.Pattern.slide`). If both homotopies preserve `S`, then `S` is contractible
(`TopComb.Multigraph.Pattern.contractibleSpace_of_slide`).
-/

@[expose] public section

noncomputable section

open Set Topology Filter unitInterval

namespace TopComb.Multigraph

universe u v

variable {V : Type u} {E : Type v}

/-- The parameter `t` with the distance to an end multiplied by `r`. -/
def approach (r : ℝ) : Bool → ℝ → ℝ
  | false, t => r * t
  | true, t => 1 - r * (1 - t)

theorem endDist_approach (l : ℕ) (r : ℝ) (b : Bool) (t : ℝ) :
    endDist l b (approach r b t) = r * endDist l b t := by
  cases b <;> (simp only [endDist, approach]; ring)

theorem approach_mem {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (b : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    approach r b t ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := ht
  obtain ⟨h2, h3⟩ := hr
  cases b
  · exact ⟨mul_pos h2 h0, by simp only [approach]; nlinarith⟩
  · exact ⟨by simp only [approach]; nlinarith, by
      simp only [approach]; nlinarith [mul_pos h2 (sub_pos.2 h1)]⟩

theorem approach_one (b : Bool) (t : ℝ) : approach 1 b t = t := by
  cases b <;> simp [approach]

variable {Γ : Multigraph V E}

theorem char_approach_zero (e : E) (b : Bool) (t : ℝ) :
    Γ.char e (approach 0 b t) = vertex (Γ.ends e b) := by
  cases b <;> simp [approach]

open Classical in
/-- The motion of a point close to the vertex `v` to this vertex along the edges, at the time
`s`. -/
def pull (l : E → ℕ) (v : V) (s : ℝ) : Γ.Realization → Γ.Realization
  | vertex u => vertex u
  | edge e t => if Γ.ends e false = v ∧ l e * (t : ℝ) < 1 then Γ.char e (approach (1 - s) false t)
      else Γ.char e (approach (1 - s) true t)

@[simp] theorem pull_vertex (l : E → ℕ) (v : V) (s : ℝ) (u : V) :
    pull l v s (vertex u : Γ.Realization) = vertex u := rfl

theorem pull_of_mem_region {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) {e : E} {b : Bool} {x : Γ.Realization}
    (hx : x ∈ Γ.region l (.move e b)) (s : ℝ) :
    pull l (Γ.ends e b) s x = Γ.char e (approach (1 - s) b (coord e x)) := by
  obtain ⟨⟨t, ht, rfl⟩, h⟩ := hx
  rw [coord_char ht] at h ⊢
  rw [char_of_mem ht]
  unfold pull
  cases b
  · exact ite_eq_left ⟨rfl, h⟩
  · refine ite_eq_right fun h' => ?_
    have h2 : (2 : ℝ) ≤ l e := by exact_mod_cast hl e
    have h3 := endDist_add_endDist_not (l e) true t
    have h4 : endDist (l e) (!true) t < 1 := h'.2
    linarith

/-- The three cases for the motion to a vertex. -/
theorem pull_cases {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) {v : V} {x : Γ.Realization}
    (hx : vertexDist l v x < 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (pull l v s x = vertex v ∧ (1 - s) * vertexDist l v x = 0) ∨ ∃ e b, Γ.ends e b = v ∧
      x ∈ Γ.region l (.move e b) ∧ pull l v s x ∈ Γ.region l (.move e b) ∧
      endDist (l e) b (coord e (pull l v s x)) = (1 - s) * endDist (l e) b (coord e x) := by
  rcases eq_vertex_or_of_vertexDist_lt hx with rfl | ⟨e, b, rfl, h⟩
  · exact Or.inl ⟨rfl, by simp⟩
  rw [pull_of_mem_region hl h]
  rcases hs.2.eq_or_lt with rfl | hs1
  · exact Or.inl ⟨by rw [sub_self, char_approach_zero], by simp⟩
  have h1 := approach_mem ⟨sub_pos.2 hs1, by linarith [hs.1]⟩ b (coord_mem h.1)
  have h2 : endDist (l e) b (coord e (Γ.char e (approach (1 - s) b (coord e x)))) =
      (1 - s) * endDist (l e) b (coord e x) := by rw [coord_char h1, endDist_approach]
  refine Or.inr ⟨e, b, rfl, h, ⟨char_mem_openEdge h1, ?_⟩, h2⟩
  rw [h2]
  have h3 := endDist_pos (zero_lt_two.trans_le (hl e)) b (coord_mem h.1)
  nlinarith [h.2, hs.1]

theorem vertexDist_pull {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) {v : V} {x : Γ.Realization}
    (hx : vertexDist l v x < 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    vertexDist l v (pull l v s x) = (1 - s) * vertexDist l v x := by
  rcases pull_cases hl hx hs with ⟨h, h'⟩ | ⟨e, b, rfl, h, h', h''⟩
  · rw [h, h', vertexDist_self]
  · rw [vertexDist_eq_endDist hl h'.1 h'.2, h'', vertexDist_eq_endDist hl h.1 h.2]

theorem vertexDist_pull_le {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) {v : V} {x : Γ.Realization}
    (hx : vertexDist l v x < 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    vertexDist l v (pull l v s x) ≤ vertexDist l v x := by
  rw [vertexDist_pull hl hx hs]
  have := vertexDist_nonneg (fun e => one_le_two.trans (hl e)) v x
  nlinarith [hs.1]

theorem vertexDist_eq_one_of_ne {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) {u v : V} (h : u ≠ v)
    {x : Γ.Realization} (hx : vertexDist l v x < 1) : vertexDist l u x = 1 :=
  (vertexDist_le_one l u x).antisymm (not_lt.1 fun h' => h (eq_of_vertexDist_lt hl h' hx))

theorem pull_zero {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) {v : V} {x : Γ.Realization}
    (hx : vertexDist l v x < 1) : pull l v 0 x = x := by
  rcases eq_vertex_or_of_vertexDist_lt hx with rfl | ⟨e, b, rfl, h⟩
  · rfl
  · rw [pull_of_mem_region hl h, sub_zero, approach_one, char_coord h.1]

theorem pull_one {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) {v : V} {x : Γ.Realization}
    (hx : vertexDist l v x < 1) : pull l v 1 x = vertex v := by
  rcases eq_vertex_or_of_vertexDist_lt hx with rfl | ⟨e, b, rfl, h⟩
  · rfl
  · rw [pull_of_mem_region hl h, sub_self, char_approach_zero]

/-- The motion to the vertex does not enter an open edge. -/
theorem mem_openEdge_of_pull {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) {v : V} {x : Γ.Realization}
    (hx : vertexDist l v x < 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {e : E}
    (h : pull l v s x ∈ Γ.openEdge e) : x ∈ Γ.openEdge e := by
  rcases pull_cases hl hx hs with ⟨h', -⟩ | ⟨e', b, rfl, h', h'', -⟩
  · rw [h'] at h
    exact absurd h (vertex_notMem_openEdge _ _)
  · obtain rfl := openEdge_disjoint h h''.1
    exact h'.1

theorem continuous_approach (b : Bool) : Continuous fun q : ℝ × ℝ => approach (1 - q.1) b q.2 := by
  cases b <;> (unfold approach; fun_prop)

/-- The motion to the vertex is continuous. -/
theorem continuousOn_pull [Finite V] [Finite E] {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) (v : V) :
    ContinuousOn (fun q : ℝ × Γ.Realization => pull l v q.1 q.2)
      (Icc 0 1 ×ˢ {x | vertexDist l v x < 1}) := by
  have hl1 : ∀ e, 1 ≤ l e := fun e => one_le_two.trans (hl e)
  rintro ⟨s, x⟩ ⟨hs, hx⟩
  rcases eq_vertex_or_of_vertexDist_lt hx with rfl | ⟨e, b, rfl, h⟩
  · refine tendsto_nhds_vertex hl1 (l := l) ?_
    have h1 : Tendsto (fun q : ℝ × Γ.Realization => vertexDist l v q.2)
        (𝓝[Icc 0 1 ×ˢ {x | vertexDist l v x < 1}] (s, vertex v)) (𝓝 0) := by
      have := ((continuous_vertexDist (Γ := Γ) hl1 v).comp continuous_snd).tendsto (s, vertex v)
      simp only [Function.comp_apply, vertexDist_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (.of_forall fun q => vertexDist_nonneg hl1 _ _) ?_
    filter_upwards [self_mem_nhdsWithin] with q hq using vertexDist_pull_le hl hq.2 hq.1
  · have h1 : ∀ᶠ q : ℝ × Γ.Realization in 𝓝 (s, x), q.2 ∈ Γ.region l (.move e b) :=
      continuous_snd.continuousAt.eventually ((isOpen_region hl _).mem_nhds h)
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.congr (f := fun q => Γ.char e (approach (1 - q.1) b (coord e q.2))) ?_ ?_
    · refine (continuous_char e).continuousAt.comp ?_
      refine (continuous_approach b).continuousAt.comp (f := fun q : ℝ × Γ.Realization =>
        (q.1, coord e q.2)) (continuous_fst.continuousAt.prodMk ?_)
      exact ContinuousAt.comp (f := fun q : ℝ × Γ.Realization => q.2)
        ((continuousOn_coord e).continuousAt ((isOpen_openEdge e).mem_nhds h.1))
        continuous_snd.continuousAt
    · filter_upwards [h1] with q hq using (pull_of_mem_region hl hq _).symm

namespace Pattern

variable {n : ℕ}

/-- The motion of the resting points to their vertices. -/
def pullRest (l : E → ℕ) (p : Γ.Pattern n) (s : ℝ) (x : Fin n → Γ.Realization) (i : Fin n) :
    Γ.Realization :=
  match p.place i with
  | .rest v => pull l v s (x i)
  | .move _ _ => x i
  | .mid _ => x i

theorem pullRest_of_rest {l : E → ℕ} {p : Γ.Pattern n} {i : Fin n} {v : V}
    (h : p.place i = .rest v) (s : ℝ) (x : Fin n → Γ.Realization) :
    p.pullRest l s x i = pull l v s (x i) := by rw [pullRest, h]

theorem pullRest_of_edge {l : E → ℕ} {p : Γ.Pattern n} {i : Fin n} {e : E}
    (h : (p.place i).edge? = some e) (s : ℝ) (x : Fin n → Γ.Realization) :
    p.pullRest l s x i = x i := by
  unfold pullRest
  cases h' : p.place i with
  | rest v => rw [h'] at h; cases h
  | move e b => rfl
  | mid e => rfl

theorem rest_or_edge (p : Γ.Pattern n) (i : Fin n) :
    (∃ v, p.place i = .rest v) ∨ ∃ e, (p.place i).edge? = some e := by
  cases p.place i with
  | rest v => exact Or.inl ⟨v, rfl⟩
  | move e b => exact Or.inr ⟨e, rfl⟩
  | mid e => exact Or.inr ⟨e, rfl⟩

/-- The motion of the resting points preserves the star. -/
theorem pullRest_mem_star {l : E → ℕ} (hl : ∀ e, 2 ≤ l e) {p : Γ.Pattern n}
    {x : Fin n → Γ.Realization} (hx : x ∈ p.star l) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    p.pullRest l s x ∈ p.star l := by
  have hr : ∀ {i v}, p.place i = .rest v → vertexDist l v (x i) < 1 := fun {i v} h => by
    have := hx.1 i
    rwa [h] at this
  -- The distances to the occupied vertices do not increase.
  have hle : ∀ i v, (p.place i).occ Γ = some v →
      vertexDist l v (p.pullRest l s x i) ≤ vertexDist l v (x i) := by
    intro i v hv
    rcases p.rest_or_edge i with ⟨u, hu⟩ | ⟨e, he⟩
    · rw [hu] at hv
      cases hv
      rw [pullRest_of_rest hu]
      exact vertexDist_pull_le hl (hr hu) hs
    · rw [pullRest_of_edge he]
  have hlt : ∀ i v, (p.place i).occ Γ = some v → vertexDist l v (x i) < 1 := fun i v hv =>
    vertexDist_lt_of_occ hv (hx.1 i)
  refine ⟨fun i => ?_, fun i v hv j hj => ?_, fun i j e he hij => ?_⟩
  · rcases p.rest_or_edge i with ⟨v, hv⟩ | ⟨e, he⟩
    · have h1 := hle i v (by rw [hv]; rfl)
      rw [hv]
      exact h1.trans_lt (hr hv)
    · rw [pullRest_of_edge he]
      exact hx.1 i
  · rcases p.rest_or_edge j with ⟨u, hu⟩ | ⟨e, he⟩
    · have huv : v ≠ u := by
        rintro rfl
        exact hj (p.occ_inj j i v (by rw [hu]; rfl) hv)
      rw [pullRest_of_rest hu s x, vertexDist_eq_one_of_ne hl huv
        ((vertexDist_pull_le hl (hr hu) hs).trans_lt (hr hu))]
      exact (hle i v hv).trans_lt (hlt i v hv)
    · rw [pullRest_of_edge he]
      exact (hle i v hv).trans_lt (hx.2.1 i v hv j hj)
  · obtain ⟨e', h1, h2⟩ := p.exists_edge i j hij
    rw [pullRest_of_edge h1, pullRest_of_edge h2]
    exact hx.2.2 i j e he hij

/-- The motion of the points on the edges to the positions with parameters `β i`; the point with
index `i` has moved by the fraction `w i` of its way. -/
def slide (p : Γ.Pattern n) (β w : Fin n → ℝ) (x : Fin n → Γ.Realization) (i : Fin n) :
    Γ.Realization :=
  match p.place i with
  | .rest v => vertex v
  | .move e _ => Γ.char e ((1 - w i) * coord e (x i) + w i * β i)
  | .mid e => Γ.char e ((1 - w i) * coord e (x i) + w i * β i)

theorem slide_of_rest {p : Γ.Pattern n} {i : Fin n} {v : V} (h : p.place i = .rest v)
    (β w : Fin n → ℝ) (x : Fin n → Γ.Realization) : p.slide β w x i = vertex v := by
  rw [slide, h]

theorem slide_of_edge {p : Γ.Pattern n} {i : Fin n} {e : E} (h : (p.place i).edge? = some e)
    (β w : Fin n → ℝ) (x : Fin n → Γ.Realization) :
    p.slide β w x i = Γ.char e ((1 - w i) * coord e (x i) + w i * β i) := by
  unfold slide
  cases h' : p.place i with
  | rest v => rw [h'] at h; cases h
  | move e b => rw [h'] at h; cases h; rfl
  | mid e => rw [h'] at h; cases h; rfl

/-- **Contractions of sets of configurations.** Let `S` be a nonempty subset of the star of a
pattern that is preserved by the motion of the resting points to their vertices. If the
configurations of `S` with all resting points at their vertices can be moved in `S` to given
positions, then `S` is contractible. -/
theorem contractibleSpace_of_slide [Finite V] [Finite E] {l : E → ℕ} (hl : ∀ e, 2 ≤ l e)
    {p : Γ.Pattern n} {S : Set (Fin n → Γ.Realization)} (hS : S ⊆ p.star l) (hne : S.Nonempty)
    (h1 : ∀ x ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, p.pullRest l s x ∈ S) (β : Fin n → ℝ)
    (w : ℝ → Fin n → ℝ) (hw : Continuous w) (hw0 : ∀ i, w 0 i = 0) (hw1 : ∀ i, w 1 i = 1)
    (h2 : ∀ x ∈ S, (∀ i v, p.place i = .rest v → x i = vertex v) → ∀ s ∈ Icc (0 : ℝ) 1,
      p.slide β (w s) x ∈ S) : ContractibleSpace S := by
  have hr : ∀ {x : Fin n → Γ.Realization}, x ∈ S → ∀ {i v}, p.place i = .rest v →
      vertexDist l v (x i) < 1 := fun {x} hx {i v} h => by
    have := (hS hx).1 i
    rwa [h] at this
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h3 : ∀ x ∈ S, ∀ i v, p.place i = .rest v → p.pullRest l 1 x i = vertex v :=
    fun x hx i v h => by rw [pullRest_of_rest h, pull_one hl (hr hx h)]
  have hc1 : Continuous fun q : I × S => p.pullRest l (q.1 : ℝ) q.2.1 := by
    refine continuous_pi fun i => ?_
    have hx : Continuous fun q : I × S => q.2.1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    rcases p.rest_or_edge i with ⟨v, hv⟩ | ⟨e, he⟩
    · simp only [pullRest_of_rest hv]
      exact (continuousOn_pull hl v).comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk hx) fun q => ⟨q.1.2, hr q.2.2 hv⟩
    · simp only [pullRest_of_edge he]
      exact hx
  let r : C(S, S) := ⟨fun x => ⟨p.pullRest l 1 x.1, h1 x.1 x.2 1 h11⟩,
    (hc1.comp (continuous_const.prodMk continuous_id : Continuous fun x : S =>
      ((1 : I), x))).subtype_mk _⟩
  have hr1 : (ContinuousMap.id S).Homotopic r := ⟨{
    toFun := fun q => ⟨p.pullRest l (q.1 : ℝ) q.2.1, h1 q.2.1 q.2.2 q.1 q.1.2⟩
    continuous_toFun := hc1.subtype_mk _
    map_zero_left := fun x => Subtype.ext (funext fun i => by
      rcases p.rest_or_edge i with ⟨v, hv⟩ | ⟨e, he⟩
      · change p.pullRest l ((0 : I) : ℝ) x.1 i = x.1 i
        rw [pullRest_of_rest hv]
        exact pull_zero hl (hr x.2 hv)
      · exact pullRest_of_edge he _ _)
    map_one_left := fun x => rfl }⟩
  obtain ⟨x₀, hx₀⟩ := hne
  have hedge : ∀ x : S, ∀ {i e}, (p.place i).edge? = some e → (r x).1 i ∈ Γ.openEdge e :=
    fun x _ _ he => mem_openEdge_of_mem_region he ((hS (r x).2).1 _)
  have hc2 : Continuous fun q : I × S => p.slide β (w (q.1 : ℝ)) (r q.2).1 := by
    refine continuous_pi fun i => ?_
    rcases p.rest_or_edge i with ⟨v, hv⟩ | ⟨e, he⟩
    · simp only [slide_of_rest hv]
      exact continuous_const
    · simp only [slide_of_edge he]
      have hwi : Continuous fun q : I × S => w (q.1 : ℝ) i :=
        (continuous_apply i).comp (hw.comp (continuous_subtype_val.comp continuous_fst))
      have hx : Continuous fun q : I × S => coord e ((r q.2).1 i) :=
        (continuousOn_coord e).comp_continuous ((continuous_apply i).comp
          (continuous_subtype_val.comp (r.continuous.comp continuous_snd))) fun q => hedge q.2 he
      exact (continuous_char e).comp
        (((continuous_const.sub hwi).mul hx).add (hwi.mul continuous_const))
  have h4 : ∀ x : S, ∀ s ∈ Icc (0 : ℝ) 1, p.slide β (w s) (r x).1 ∈ S := fun x s hs =>
    h2 _ (r x).2 (h3 x.1 x.2) s hs
  have hr2 : r.Homotopic (ContinuousMap.const S
      ⟨p.slide β (w 1) (r ⟨x₀, hx₀⟩).1, h4 ⟨x₀, hx₀⟩ 1 h11⟩) := ⟨{
    toFun := fun q => ⟨p.slide β (w (q.1 : ℝ)) (r q.2).1, h4 q.2 q.1 q.1.2⟩
    continuous_toFun := hc2.subtype_mk _
    map_zero_left := fun x => Subtype.ext (funext fun i => by
      change p.slide β (w ((0 : I) : ℝ)) (r x).1 i = (r x).1 i
      rcases p.rest_or_edge i with ⟨v, hv⟩ | ⟨e, he⟩
      · rw [slide_of_rest hv]
        exact (h3 x.1 x.2 i v hv).symm
      · rw [slide_of_edge he, Icc.coe_zero, hw0, sub_zero, one_mul, zero_mul, add_zero,
          char_coord (hedge x he)])
    map_one_left := fun x => Subtype.ext (funext fun i => by
      change p.slide β (w ((1 : I) : ℝ)) (r x).1 i = p.slide β (w 1) (r ⟨x₀, hx₀⟩).1 i
      rcases p.rest_or_edge i with ⟨v, hv⟩ | ⟨e, he⟩
      · rw [slide_of_rest hv, slide_of_rest hv]
      · rw [slide_of_edge he, slide_of_edge he, Icc.coe_one, hw1]
        simp) }⟩
  exact (contractible_iff_id_nullhomotopic S).2 ⟨_, hr1.trans hr2⟩

end Pattern

end TopComb.Multigraph
