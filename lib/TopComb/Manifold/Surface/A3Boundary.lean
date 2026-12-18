module

public import TopComb.Manifold.Surface.A3Circle
public import TopComb.Manifold.Surface.A2Complex

/-!
# The boundary circles of a polygon complex

Half A3 of the normal form of closed surfaces (track SF of Theorem 1.7(b) of arXiv:2107.09816).
The free boundary of the polygon complexes met in the induction over the handles is a disjoint
union of circles, each a cycle of free edges. This is recorded combinatorially in
`PolyComplex.Bdry`: a list of cycles of oriented free edges, consecutive edges of a cycle meeting
at their ends, every free edge in exactly one cycle and the starting vertices all distinct.

The boundary circle of a cycle `L` with `n` edges is the `1`-periodic curve `C.curve L`, running
through the `k`-th oriented edge of `L` for `t ∈ [k / n, (k + 1) / n]`. The curves of the cycles
are injective on `[0, 1)` with disjoint images (`Bdry.curve_inj`), and their images cover the
free boundary (`Bdry.freeBoundary_eq`).

## Main definitions and results

* `TopComb.Surface.CycChain`: a cyclic chain of a relation.
* `TopComb.Surface.PolyComplex.Bdry`: the boundary cycles of a polygon complex.
* `TopComb.Surface.PolyComplex.curve`: the boundary curve of a cycle; `curve_eq`, its value on
  the `k`-th edge; `continuous_curve`.
* `TopComb.Surface.PolyComplex.eq_point_of_proj_eq`: an interior point of a free edge is glued to
  nothing.
* `TopComb.Surface.PolyComplex.Bdry.curve_inj`: injectivity of the boundary curves.
-/

@[expose] public section

open Set Topology Function Real

noncomputable section

namespace TopComb.Surface

/-! ### Cyclic chains -/

/-- A cyclic chain: consecutive elements are related, and so are the last and the first. -/
def CycChain {α : Type*} (R : α → α → Prop) (L : List α) : Prop :=
  L.IsChain R ∧ ∀ a ∈ L.getLast?, ∀ b ∈ L.head?, R a b

theorem CycChain.getElem {α : Type*} {R : α → α → Prop} {L : List α} (h : CycChain R L)
    {k : ℕ} (hk : k < L.length) :
    R L[k] (L[(k + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
  by_cases hk1 : k + 1 < L.length
  · have := List.isChain_iff_getElem.1 h.1 k hk1
    simpa [Nat.mod_eq_of_lt hk1] using this
  · have hkl : k = L.length - 1 := by omega
    have hne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hmod : (k + 1) % L.length = 0 := by rw [show k + 1 = L.length by omega, Nat.mod_self]
    have h1 : L[k] ∈ L.getLast? := by
      rw [List.getLast?_eq_getElem?]; simp [hkl]
    have h2 : L[0]'(by omega) ∈ L.head? := by
      rw [List.head?_eq_getElem?]; simp
    have := h.2 _ h1 _ h2
    simpa [hmod] using this

theorem CycChain.append_comm {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h : CycChain R (l₁ ++ l₂)) : CycChain R (l₂ ++ l₁) := by
  rcases l₁.eq_nil_or_concat with rfl | ⟨l₁', a, rfl⟩
  · simpa using h
  rcases l₂ with _ | ⟨b, l₂'⟩
  · simpa using h
  obtain ⟨hc, hcyc⟩ := h
  rw [List.isChain_append] at hc
  obtain ⟨hc₁, hc₂, hj⟩ := hc
  refine ⟨List.isChain_append.2 ⟨hc₂, hc₁, ?_⟩, ?_⟩
  · intro x hx y hy
    apply hcyc x _ y _
    · rw [Option.mem_def] at hx ⊢
      rw [List.getLast?_append, hx]; rfl
    · rw [Option.mem_def] at hy ⊢
      rw [List.head?_append, hy]; rfl
  · intro x hx y hy
    apply hj x _ y _
    · rw [Option.mem_def] at hx ⊢
      rw [List.getLast?_append] at hx
      simpa using hx
    · rw [Option.mem_def] at hy ⊢
      simpa using hy

theorem CycChain.rotate {α : Type*} {R : α → α → Prop} {L : List α} (h : CycChain R L)
    (r : ℕ) : CycChain R (L.rotate r) := by
  rw [List.rotate_eq_drop_append_take_mod]
  apply CycChain.append_comm
  rw [List.take_append_drop]
  exact h

theorem getD_of_lt {α : Type*} (L : List α) (d : α) {k : ℕ} (hk : k < L.length) :
    L.getD k d = L[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

/-! ### Oriented edges and their points -/

namespace PolyComplex

variable (C : PolyComplex)

/-- An oriented edge: an edge and a flag, `true` if it is run through from parameter `1` to
parameter `0`. -/
abbrev OEdge : Type := (C.ι × ℕ) × Bool

/-- The point at parameter `τ` of an oriented edge. -/
def opt (x : C.OEdge) (τ : ℝ) : C.Space := C.proj (C.point x.1 (flipParam x.2 τ))

/-- The starting point of an oriented edge. -/
def startPt (x : C.OEdge) : C.Space := C.opt x 0

/-- The end point of an oriented edge. -/
def endPt (x : C.OEdge) : C.Space := C.opt x 1

/-- The oriented edge run through in the opposite direction. -/
def revO (x : C.OEdge) : C.OEdge := (x.1, !x.2)

theorem opt_revO (x : C.OEdge) (τ : ℝ) : C.opt (C.revO x) τ = C.opt x (1 - τ) := by
  unfold opt revO
  cases x.2 <;> simp [flipParam]

theorem startPt_revO (x : C.OEdge) : C.startPt (C.revO x) = C.endPt x := by
  rw [startPt, opt_revO, sub_zero]; rfl

theorem endPt_revO (x : C.OEdge) : C.endPt (C.revO x) = C.startPt x := by
  rw [endPt, opt_revO, sub_self]; rfl

theorem revO_revO (x : C.OEdge) : C.revO (C.revO x) = x := by
  simp [revO]

/-- The reversed cycle. -/
def revL (L : List C.OEdge) : List C.OEdge := L.reverse.map C.revO

theorem length_revL (L : List C.OEdge) : (C.revL L).length = L.length := by simp [revL]

theorem continuous_edgeDisk (m k : ℕ) : Continuous (edgeDisk m k) := by
  unfold edgeDisk polarD
  refine Continuous.subtype_mk ?_ _
  exact continuous_polar.comp (continuous_const.prodMk (by fun_prop))

theorem continuous_point (x : C.ι × ℕ) : Continuous (C.point x) := by
  unfold point
  exact continuous_sigmaMk.comp (continuous_edgeDisk _ _)

theorem continuous_flipParam (b : Bool) : Continuous (flipParam b) := by
  cases b
  · exact continuous_id
  · exact continuous_const.sub continuous_id

theorem continuous_opt (x : C.OEdge) : Continuous (C.opt x) :=
  C.continuous_proj.comp ((C.continuous_point _).comp (continuous_flipParam _))

/-- The link relation of consecutive oriented edges of a cycle. -/
def Link (x y : C.OEdge) : Prop := C.endPt x = C.startPt y

/-! ### Edge points -/

theorem edgeDisk_eq_edgeDisk {m k k' : ℕ} (hk : k < m) (hk' : k' < m) {σ τ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (h : edgeDisk m k σ = edgeDisk m k' τ) : k = k' ∧ σ = τ := by
  unfold edgeDisk at h
  rw [polarD_eq_polarD_iff] at h
  obtain ⟨-, h | ⟨z, hz⟩⟩ := h
  · norm_num at h
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  unfold edgeTurn at hz
  have hz2 := congrArg (· * (m : ℝ)) hz
  simp only [add_mul, div_mul_cancel₀ _ hm.ne'] at hz2
  · have h1 : ((k : ℤ) - k' - z * m : ℝ) = τ - σ := by push_cast; linarith
    have h2 : ((k : ℤ) - k' - z * m : ℤ) = 0 := by
      have a1 : (((k : ℤ) - k' - z * m : ℤ) : ℝ) < 1 := by push_cast; linarith [hτ.2, hσ.1]
      have a2 : (-1 : ℝ) < (((k : ℤ) - k' - z * m : ℤ) : ℝ) := by
        push_cast; linarith [hτ.1, hσ.2]
      have b1 : ((k : ℤ) - k' - z * m : ℤ) < 1 := by exact_mod_cast a1
      have b2 : (-1 : ℤ) < ((k : ℤ) - k' - z * m : ℤ) := by exact_mod_cast a2
      omega
    have hστ : σ = τ := by
      have := h1
      rw [show ((k : ℤ) - k' - z * m : ℝ) = (((k : ℤ) - k' - z * m : ℤ) : ℝ) by push_cast; ring,
        h2] at this
      push_cast at this
      linarith
    refine ⟨?_, hστ⟩
    have hz0 : z = 0 := by
      rcases lt_trichotomy z 0 with hz' | hz' | hz'
      · have : z * (m : ℤ) ≤ -(m : ℤ) := by nlinarith
        omega
      · exact hz'
      · have : (m : ℤ) ≤ z * (m : ℤ) := by nlinarith
        omega
    subst hz0
    omega

/-- Equal edge points with an interior parameter on one side lie on the same edge, at the same
parameter. -/
theorem point_eq_point {x f : C.ι × ℕ} (hx : C.IsEdge x) (hf : C.IsEdge f) {σ τ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Ioo (0 : ℝ) 1) (h : C.point x σ = C.point f τ) :
    x = f ∧ σ = τ := by
  unfold point at h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
  have h2' := eq_of_heq h2
  obtain ⟨j, k⟩ := x
  obtain ⟨j', k'⟩ := f
  simp only at h1
  subst h1
  unfold IsEdge at hx hf
  obtain ⟨hk, hστ⟩ := edgeDisk_eq_edgeDisk hx hf hσ hτ h2'
  exact ⟨Prod.ext rfl hk, hστ⟩

/-- **Interior points of free edges are glued to nothing.** -/
theorem eq_point_of_proj_eq {f : C.ι × ℕ} (hf : C.IsEdge f) (hfree : C.pair f = f) {τ : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) 1) {a : C.Pt} (h : C.proj a = C.proj (C.point f τ)) :
    a = C.point f τ := by
  have key : ∀ a b, Relation.EqvGen C.Rel a b → (a = C.point f τ ↔ b = C.point f τ) := by
    intro a b hab
    induction hab with
    | rel a b hr =>
      obtain ⟨x, hx, hne, σ, hσ, rfl, rfl⟩ := hr
      constructor
      · intro h'
        obtain ⟨rfl, -⟩ := C.point_eq_point hx hf hσ hτ h'
        exact absurd hfree hne
      · intro h'
        obtain ⟨hpx, -⟩ := C.point_eq_point (C.isEdge_pair hx) hf (flipParam_mem hσ) hτ h'
        have hxf : x = f := by rw [← C.pair_pair x hx, hpx, hfree]
        exact absurd (hpx.trans hxf.symm) hne
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (key _ _ (C.proj_eq_proj_iff.1 h)).2 rfl

/-! ### The boundary curve of a cycle -/

/-- The boundary curve of a cycle `L` of `n` oriented edges: for `t ∈ [k / n, (k + 1) / n]` it
runs through the `k`-th oriented edge; it is `1`-periodic. -/
def curve (L : List C.OEdge) (hL : L ≠ []) (t : ℝ) : C.Space :=
  C.opt (L.getD ⌊(L.length : ℝ) * Int.fract t⌋₊ (L.head hL))
    ((L.length : ℝ) * Int.fract t - ⌊(L.length : ℝ) * Int.fract t⌋₊)

theorem curve_add_one (L : List C.OEdge) (hL : L ≠ []) (t : ℝ) :
    C.curve L hL (t + 1) = C.curve L hL t := by
  simp [curve]

theorem curve_add_int (L : List C.OEdge) (hL : L ≠ []) (t : ℝ) (k : ℤ) :
    C.curve L hL (t + k) = C.curve L hL t := by
  simp [curve]

theorem link_getElem {L : List C.OEdge} (hl : CycChain C.Link L) {k : ℕ} (hk : k < L.length) :
    C.endPt L[k] = C.startPt (L[(k + 1) % L.length]'(Nat.mod_lt _ (by omega))) :=
  CycChain.getElem hl hk

/-- **The boundary curve on the `k`-th edge.** -/
theorem curve_eq {L : List C.OEdge} (hL : L ≠ []) (hl : CycChain C.Link L) {k : ℕ}
    (hk : k < L.length) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (M : ℤ) :
    C.curve L hL ((k + τ) / L.length + M) = C.opt L[k] τ := by
  have hn : (0 : ℝ) < L.length := by exact_mod_cast (show 0 < L.length by omega)
  rw [curve_add_int]
  have hu0 : 0 ≤ (k + τ) / L.length := div_nonneg (by linarith [hτ.1]) hn.le
  have hu1 : (k + τ) / L.length ≤ 1 := by
    rw [div_le_one hn]
    have : (k : ℝ) + 1 ≤ L.length := by exact_mod_cast hk
    linarith [hτ.2]
  rcases hu1.lt_or_eq with hu1 | hu1
  · unfold curve
    rw [Int.fract_eq_self.2 ⟨hu0, hu1⟩, mul_div_cancel₀ _ hn.ne']
    rcases hτ.2.lt_or_eq with hτ1 | rfl
    · have hfl : ⌊(k : ℝ) + τ⌋₊ = k := by
        rw [Nat.floor_eq_iff (by linarith [hτ.1])]
        exact ⟨by linarith [hτ.1], by linarith⟩
      rw [hfl, getD_of_lt _ _ hk]
      congr 1
      ring
    · have hk1 : k + 1 < L.length := by
        have : ((k : ℝ) + 1) < L.length := by rwa [div_lt_one hn] at hu1
        exact_mod_cast this
      have hfl : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by exact_mod_cast Nat.floor_natCast (k + 1)
      rw [hfl, getD_of_lt _ _ hk1]
      have := C.link_getElem hl hk
      simp only [Nat.mod_eq_of_lt hk1] at this
      rw [endPt] at this
      rw [this, startPt]
      congr 1
      push_cast
      ring
  · have hτ1 : τ = 1 := by
      have : (k : ℝ) + τ = L.length := by rwa [div_eq_one_iff_eq hn.ne'] at hu1
      have hk' : (k : ℝ) + 1 ≤ L.length := by exact_mod_cast hk
      linarith [hτ.2]
    subst hτ1
    have hkl : k + 1 = L.length := by
      have : (k : ℝ) + 1 = L.length := by rwa [div_eq_one_iff_eq hn.ne'] at hu1
      exact_mod_cast this
    unfold curve
    rw [hu1, Int.fract_one, mul_zero, Nat.floor_zero, getD_of_lt _ _ (by omega)]
    have := C.link_getElem hl hk
    simp only [hkl, Nat.mod_self] at this
    rw [endPt] at this
    rw [this, startPt]
    simp

/-- A function on `ℝ` continuous on each interval `[k / n, (k + 1) / n]` is continuous. -/
theorem continuous_of_continuousOn_Icc_int {X : Type*} [TopologicalSpace X] {f : ℝ → X} {n : ℕ}
    (hn : 0 < n) (h : ∀ k : ℤ, ContinuousOn f (Icc (k / n) ((k + 1) / n))) : Continuous f := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine continuous_iff_continuousAt.2 fun t => ?_
  set k := ⌊(n : ℝ) * t⌋ with hkdef
  have hk1 : (k : ℝ) ≤ n * t := Int.floor_le _
  have hk2 : n * t < k + 1 := Int.lt_floor_add_one _
  have hlo : (k : ℝ) / n ≤ t := by rw [div_le_iff₀ hn']; linarith
  have hhi : t < ((k : ℝ) + 1) / n := by rw [lt_div_iff₀ hn']; linarith
  rw [continuousAt_iff_continuous_left_right]
  constructor
  · rcases hlo.lt_or_eq with hlo' | hlo'
    · exact ((h k) t ⟨hlo, hhi.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem ⟨hlo', hhi.le⟩)
    · have hm : t ∈ Ioc (((k - 1 : ℤ) : ℝ) / n) ((((k - 1 : ℤ) : ℝ) + 1) / n) := by
        push_cast
        refine ⟨?_, by rw [← hlo']; ring_nf; rfl⟩
        rw [← hlo']
        exact div_lt_div_of_pos_right (by linarith) hn'
      exact ((h (k - 1)) t (Ioc_subset_Icc_self hm)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem hm)
  · exact ((h k) t ⟨hlo, hhi.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨hlo, hhi⟩)

theorem continuous_curve {L : List C.OEdge} (hL : L ≠ []) (hl : CycChain C.Link L) :
    Continuous (C.curve L hL) := by
  have hn : 0 < L.length := List.length_pos_of_ne_nil hL
  have hn' : (0 : ℝ) < L.length := by exact_mod_cast hn
  refine continuous_of_continuousOn_Icc_int hn fun k => ?_
  set k' := k % (L.length : ℤ) with hk'
  set M := k / (L.length : ℤ) with hM
  have hk'0 : 0 ≤ k' := Int.emod_nonneg _ (by omega)
  have hk'n : k' < L.length := Int.emod_lt_of_pos _ (by omega)
  have hkk : k = k' + L.length * M := (Int.emod_add_mul_ediv k L.length).symm
  have hk'nat : (k'.toNat : ℤ) = k' := Int.toNat_of_nonneg hk'0
  have hlt : k'.toNat < L.length := by omega
  have heq : ∀ t ∈ Icc ((k : ℝ) / L.length) ((k + 1) / L.length),
      C.curve L hL t = C.opt L[k'.toNat] (L.length * t - k) := by
    intro t ht
    have hτ : (L.length : ℝ) * t - k ∈ Icc (0 : ℝ) 1 := by
      constructor
      · have := ht.1; rw [div_le_iff₀ hn'] at this; linarith
      · have := ht.2; rw [le_div_iff₀ hn'] at this; linarith
    rw [← C.curve_eq hL hl hlt hτ M]
    congr 1
    have hkr : (k : ℝ) = (k'.toNat : ℝ) + L.length * M := by
      have : ((k : ℤ) : ℝ) = ((k' + L.length * M : ℤ) : ℝ) := by rw [← hkk]
      push_cast at this
      rw [this]
      congr 1
      exact_mod_cast hk'nat.symm
    field_simp
    rw [hkr]
    ring
  refine ContinuousOn.congr ?_ heq
  exact ((C.continuous_opt _).comp ((continuous_const.mul continuous_id).sub
    continuous_const)).continuousOn

theorem curve_mem_range_opt {L : List C.OEdge} (hL : L ≠ []) (t : ℝ) :
    ∃ x ∈ L, ∃ τ ∈ Ico (0 : ℝ) 1, C.curve L hL t = C.opt x τ := by
  have hn : 0 < L.length := List.length_pos_of_ne_nil hL
  have hn' : (0 : ℝ) < L.length := by exact_mod_cast hn
  set u := (L.length : ℝ) * Int.fract t with hu
  have hu0 : 0 ≤ u := mul_nonneg hn'.le (Int.fract_nonneg t)
  have hu1 : u < L.length := by
    rw [hu]; nth_rw 2 [← mul_one (L.length : ℝ)]
    exact mul_lt_mul_of_pos_left (Int.fract_lt_one t) hn'
  have hfl : ⌊u⌋₊ < L.length := by
    rw [Nat.floor_lt hu0]; exact hu1
  refine ⟨L[⌊u⌋₊], List.getElem_mem _, u - ⌊u⌋₊, ⟨by linarith [Nat.floor_le hu0],
    by linarith [Nat.lt_floor_add_one u]⟩, ?_⟩
  unfold curve
  rw [← hu, getD_of_lt _ _ hfl]

/-- The value of the boundary curve on `[0, 1)`: the point at parameter `τ ∈ [0, 1)` of the
`k`-th edge, for `t = (k + τ) / n`. -/
theorem curve_Ico {L : List C.OEdge} (hL : L ≠ []) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ∃ (k : ℕ) (hk : k < L.length), ∃ τ ∈ Ico (0 : ℝ) 1,
      t = (k + τ) / L.length ∧ C.curve L hL t = C.opt L[k] τ := by
  have hn : 0 < L.length := List.length_pos_of_ne_nil hL
  have hn' : (0 : ℝ) < L.length := by exact_mod_cast hn
  set u := (L.length : ℝ) * t with hu
  have hu0 : 0 ≤ u := mul_nonneg hn'.le ht.1
  have hu1 : u < L.length := by
    rw [hu]; nth_rw 2 [← mul_one (L.length : ℝ)]
    exact mul_lt_mul_of_pos_left ht.2 hn'
  have hfl : ⌊u⌋₊ < L.length := by rw [Nat.floor_lt hu0]; exact hu1
  refine ⟨⌊u⌋₊, hfl, u - ⌊u⌋₊, ⟨by linarith [Nat.floor_le hu0],
    by linarith [Nat.lt_floor_add_one u]⟩, ?_, ?_⟩
  · field_simp; ring
  · unfold curve
    rw [Int.fract_eq_self.2 ht, getD_of_lt _ _ hfl]

theorem flipParam_mem_Ioo {b : Bool} {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    flipParam b τ ∈ Ioo (0 : ℝ) 1 := by
  cases b
  · exact hτ
  · exact ⟨by simp [flipParam]; linarith [hτ.2], by simp [flipParam]; linarith [hτ.1]⟩

theorem flipParam_injective (b : Bool) : Injective (flipParam b) := fun a a' h => by
  rw [← flipParam_flipParam b a, h, flipParam_flipParam]

/-- Every real number is `(k + τ) / n + M` with `k < n`, `τ ∈ [0, 1)`, `M ∈ ℤ`. -/
theorem exists_decomp {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ∃ k < n, ∃ τ ∈ Ico (0 : ℝ) 1, ∃ M : ℤ, t = (k + τ) / n + M := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set u := (n : ℝ) * Int.fract t with hu
  have hu0 : 0 ≤ u := mul_nonneg hn'.le (Int.fract_nonneg t)
  have hu1 : u < n := by
    rw [hu]; nth_rw 2 [← mul_one (n : ℝ)]
    exact mul_lt_mul_of_pos_left (Int.fract_lt_one t) hn'
  refine ⟨⌊u⌋₊, (Nat.floor_lt hu0).2 hu1, u - ⌊u⌋₊, ⟨by linarith [Nat.floor_le hu0],
    by linarith [Nat.lt_floor_add_one u]⟩, ⌊t⌋, ?_⟩
  have : (⌊u⌋₊ + (u - ⌊u⌋₊)) / n = Int.fract t := by
    rw [add_sub_cancel, hu]; field_simp
  rw [this, Int.fract_add_floor]

/-- The ends of the oriented edges of a cycle are the starts, rotated by one. -/
theorem map_endPt {L : List C.OEdge} (hl : CycChain C.Link L) :
    L.map C.endPt = (L.map C.startPt).rotate 1 := by
  apply List.ext_getElem (by simp)
  intro k hk hk'
  simp only [List.length_map] at hk
  rw [List.getElem_map, List.getElem_rotate, List.getElem_map]
  have := C.link_getElem hl hk
  simp only [List.length_map]
  exact this

theorem cycChain_revL {L : List C.OEdge} (hl : CycChain C.Link L) : CycChain C.Link (C.revL L) := by
  unfold revL
  refine ⟨?_, ?_⟩
  · rw [List.isChain_map, List.isChain_reverse]
    refine hl.1.imp fun a b h => ?_
    simp only [Link] at h ⊢
    rw [endPt_revO, startPt_revO, h]
  · intro a ha b hb
    rw [List.getLast?_map, List.getLast?_reverse] at ha
    rw [List.head?_map, List.head?_reverse] at hb
    simp only [Option.mem_def, Option.map_eq_some_iff] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    simp only [Link]
    rw [endPt_revO, startPt_revO]
    exact (hl.2 b' hb' a' ha').symm

theorem cycChain_rotate {L : List C.OEdge} (hl : CycChain C.Link L) (r : ℕ) :
    CycChain C.Link (L.rotate r) := hl.rotate r

theorem revL_ne_nil {L : List C.OEdge} (hL : L ≠ []) : C.revL L ≠ [] := by
  simpa [revL] using hL

theorem getElem_revL (L : List C.OEdge) {k : ℕ} (hk : k < (C.revL L).length) :
    (C.revL L)[k] = C.revO (L[L.length - 1 - k]'(by rw [length_revL] at hk; omega)) := by
  simp [revL, List.getElem_reverse]

/-- The boundary curve of the reversed cycle runs backwards. -/
theorem curve_revL {L : List C.OEdge} (hL : L ≠ []) (hl : CycChain C.Link L) (t : ℝ) :
    C.curve (C.revL L) (C.revL_ne_nil hL) t = C.curve L hL (-t) := by
  have hn : 0 < L.length := List.length_pos_of_ne_nil hL
  have hn' : (0 : ℝ) < L.length := by exact_mod_cast hn
  obtain ⟨k, hk, τ, hτ, M, rfl⟩ := exists_decomp hn t
  have hk' : k < (C.revL L).length := by rw [length_revL]; exact hk
  have h1 := C.curve_eq (C.revL_ne_nil hL) (C.cycChain_revL hl) hk' (Ico_subset_Icc_self hτ) M
  rw [length_revL] at h1
  rw [h1, getElem_revL, opt_revO]
  have hτ' : 1 - τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have h2 := C.curve_eq hL hl (k := L.length - 1 - k) (by omega) hτ' (-M - 1)
  rw [← h2]
  congr 1
  have : ((L.length - 1 - k : ℕ) : ℝ) = L.length - 1 - k := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [this]
  field_simp
  push_cast
  ring

/-- The boundary curve of a rotated cycle. -/
theorem curve_rotate {L : List C.OEdge} (hL : L ≠ []) (hl : CycChain C.Link L) (r : ℕ)
    (hr : L.rotate r ≠ []) (t : ℝ) :
    C.curve (L.rotate r) hr t = C.curve L hL (t + r / L.length) := by
  have hn : 0 < L.length := List.length_pos_of_ne_nil hL
  have hn' : (0 : ℝ) < L.length := by exact_mod_cast hn
  obtain ⟨k, hk, τ, hτ, M, rfl⟩ := exists_decomp hn t
  have hk' : k < (L.rotate r).length := by rw [List.length_rotate]; exact hk
  have h1 := C.curve_eq hr (C.cycChain_rotate hl r) hk' (Ico_subset_Icc_self hτ) M
  rw [List.length_rotate] at h1
  rw [h1, List.getElem_rotate]
  obtain ⟨q, hq⟩ : ∃ q, q = (k + r) / L.length := ⟨_, rfl⟩
  have h2 := C.curve_eq hL hl (k := (k + r) % L.length) (Nat.mod_lt _ hn)
    (Ico_subset_Icc_self hτ) (M + (q : ℤ))
  rw [← h2]
  congr 1
  have hdm : (((k + r) % L.length : ℕ) : ℝ) = k + r - L.length * (q : ℝ) := by
    have : (((k + r) % L.length : ℕ) : ℝ) + L.length * (q : ℝ) = k + r := by
      rw [hq]; exact_mod_cast Nat.mod_add_div (k + r) L.length
    linarith
  rw [hdm, Int.cast_add, Int.cast_natCast]
  field_simp
  ring

/-! ### The boundary cycles -/

/-- **The boundary cycles of a polygon complex**: a list of cycles of oriented free edges,
consecutive edges of a cycle meeting at their ends (`link`), every free edge in exactly one cycle
(`nodup_edge`, `cover`), and the starting points of the oriented edges pairwise distinct
(`nodup_start`). -/
structure Bdry where
  /-- The cycles. -/
  cyc : List (List C.OEdge)
  ne_nil : ∀ L ∈ cyc, L ≠ []
  free : ∀ L ∈ cyc, ∀ x ∈ L, C.IsEdge x.1 ∧ C.pair x.1 = x.1
  link : ∀ L ∈ cyc, CycChain C.Link L
  nodup_edge : (cyc.flatten.map Prod.fst).Nodup
  nodup_start : (cyc.flatten.map C.startPt).Nodup
  cover : ∀ f, C.IsEdge f → C.pair f = f → ∃ L ∈ cyc, ∃ x ∈ L, x.1 = f

variable {C}

namespace Bdry

variable (B : C.Bdry)

theorem eq_of_map_eq {β : Type*} {f : C.OEdge → β} (hnd : (B.cyc.flatten.map f).Nodup)
    {L L' : List C.OEdge} (hL : L ∈ B.cyc) (hL' : L' ∈ B.cyc) {k k' : ℕ} (hk : k < L.length)
    (hk' : k' < L'.length) (h : f L[k] = f L'[k']) : L = L' ∧ k = k' := by
  rw [List.map_flatten, List.nodup_flatten, List.pairwise_map] at hnd
  obtain ⟨hnd1, hnd2⟩ := hnd
  by_cases hLL : L = L'
  · subst hLL
    refine ⟨rfl, ?_⟩
    have hn := hnd1 _ (List.mem_map_of_mem hL)
    have := (List.Nodup.getElem_inj_iff hn (i := k) (j := k') (hi := by simpa using hk)
      (hj := by simpa using hk')).1 (by simpa using h)
    exact this
  · exfalso
    have hs : Std.Symm (fun L L' : List C.OEdge => (L.map f).Disjoint (L'.map f)) :=
      ⟨fun _ _ h => h.symm⟩
    have hd := hnd2.forall hL hL' hLL
    exact hd (List.mem_map_of_mem (List.getElem_mem hk))
      (h ▸ List.mem_map_of_mem (List.getElem_mem hk'))

theorem free_getElem {L : List C.OEdge} (hL : L ∈ B.cyc) {k : ℕ} (hk : k < L.length) :
    C.IsEdge L[k].1 ∧ C.pair L[k].1 = L[k].1 := B.free L hL _ (List.getElem_mem hk)

theorem curve_inj_aux {L L' : List C.OEdge} (hL : L ∈ B.cyc) (hL' : L' ∈ B.cyc) {k k' : ℕ}
    (hk : k < L.length) (hk' : k' < L'.length) {τ τ' : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hτ' : τ' ∈ Icc (0 : ℝ) 1) (h : C.opt L'[k'] τ' = C.opt L[k] τ) :
    L = L' ∧ k = k' ∧ τ = τ' := by
  obtain ⟨hfe, hff⟩ := B.free_getElem hL hk
  have h1 := C.eq_point_of_proj_eq hfe hff (flipParam_mem_Ioo hτ) h
  obtain ⟨he, hp⟩ := C.point_eq_point (B.free_getElem hL' hk').1 hfe (flipParam_mem hτ')
    (flipParam_mem_Ioo hτ) h1
  obtain ⟨rfl, rfl⟩ := B.eq_of_map_eq B.nodup_edge hL hL' hk hk' he.symm
  exact ⟨rfl, rfl, (flipParam_injective _ hp).symm⟩

/-- **Injectivity of the boundary curves**: on `[0, 1)` the boundary curves of the cycles are
injective, with disjoint images. -/
theorem curve_inj {L L' : List C.OEdge} (hL : L ∈ B.cyc) (hL' : L' ∈ B.cyc) {t t' : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) (ht' : t' ∈ Ico (0 : ℝ) 1)
    (h : C.curve L (B.ne_nil L hL) t = C.curve L' (B.ne_nil L' hL') t') : L = L' ∧ t = t' := by
  obtain ⟨k, hk, τ, hτ, rfl, hc⟩ := C.curve_Ico (B.ne_nil L hL) ht
  obtain ⟨k', hk', τ', hτ', rfl, hc'⟩ := C.curve_Ico (B.ne_nil L' hL') ht'
  rw [hc, hc'] at h
  rcases hτ.1.lt_or_eq with hτ0 | rfl
  · obtain ⟨rfl, rfl, rfl⟩ := B.curve_inj_aux hL hL' hk hk' ⟨hτ0, hτ.2⟩
      (Ico_subset_Icc_self hτ') h.symm
    exact ⟨rfl, rfl⟩
  rcases hτ'.1.lt_or_eq with hτ0' | rfl
  · obtain ⟨rfl, rfl, rfl⟩ := B.curve_inj_aux hL' hL hk' hk ⟨hτ0', hτ'.2⟩
      (Ico_subset_Icc_self hτ) h
    exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := B.eq_of_map_eq B.nodup_start hL hL' hk hk' h
  exact ⟨rfl, rfl⟩

theorem curve_injOn {L : List C.OEdge} (hL : L ∈ B.cyc) :
    InjOn (C.curve L (B.ne_nil L hL)) (Ico 0 1) := fun _ ht _ ht' h =>
  (B.curve_inj hL hL ht ht' h).2

theorem curve_eq_curve {L L' : List C.OEdge} (hL : L ∈ B.cyc) (hL' : L' ∈ B.cyc) {t t' : ℝ}
    (h : C.curve L (B.ne_nil L hL) t = C.curve L' (B.ne_nil L' hL') t') :
    L = L' ∧ ∃ M : ℤ, t = t' + M := by
  have h' : C.curve L (B.ne_nil L hL) (Int.fract t) = C.curve L' (B.ne_nil L' hL') (Int.fract t') := by
    rw [← curve_add_int _ _ _ _ ⌊t⌋, ← curve_add_int _ _ _ (Int.fract t') ⌊t'⌋,
      Int.fract_add_floor, Int.fract_add_floor]
    exact h
  obtain ⟨rfl, ht⟩ := B.curve_inj hL hL' ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    ⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩ h'
  refine ⟨rfl, ⌊t⌋ - ⌊t'⌋, ?_⟩
  push_cast
  linarith [Int.fract_add_floor t, Int.fract_add_floor t']

theorem curve_mem_freeBoundary {L : List C.OEdge} (hL : L ∈ B.cyc) (t : ℝ) :
    C.curve L (B.ne_nil L hL) t ∈ C.freeBoundary := by
  obtain ⟨x, hx, τ, hτ, h⟩ := C.curve_mem_range_opt (B.ne_nil L hL) t
  exact ⟨x.1, (B.free L hL x hx).1, (B.free L hL x hx).2, flipParam x.2 τ,
    flipParam_mem (Ico_subset_Icc_self hτ), h⟩

theorem exists_curve_of_mem_freeBoundary {q : C.Space} (hq : q ∈ C.freeBoundary) :
    ∃ L, ∃ hL : L ∈ B.cyc, ∃ t, q = C.curve L (B.ne_nil L hL) t := by
  obtain ⟨f, hf, hfree, τ, hτ, rfl⟩ := hq
  obtain ⟨L, hL, x, hx, rfl⟩ := B.cover f hf hfree
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  refine ⟨L, hL, (k + flipParam L[k].2 τ) / L.length, ?_⟩
  have := C.curve_eq (B.ne_nil L hL) (B.link L hL) hk (τ := flipParam L[k].2 τ) (flipParam_mem hτ) 0
  rw [Int.cast_zero, add_zero] at this
  rw [this, opt, flipParam_flipParam]

theorem startPt_eq_curve {L : List C.OEdge} (hL : L ∈ B.cyc) {k : ℕ} (hk : k < L.length) :
    C.startPt L[k] = C.curve L (B.ne_nil L hL) (k / L.length) := by
  have := C.curve_eq (B.ne_nil L hL) (B.link L hL) hk (τ := 0) ⟨le_rfl, zero_le_one⟩ 0
  rw [Int.cast_zero, add_zero, add_zero] at this
  rw [this]; rfl

/-! ### Changing the list of cycles -/

/-- The boundary cycles in another order. -/
def ofPerm {cyc' : List (List C.OEdge)} (h : B.cyc.Perm cyc') : C.Bdry where
  cyc := cyc'
  ne_nil L hL := B.ne_nil L (h.mem_iff.2 hL)
  free L hL := B.free L (h.mem_iff.2 hL)
  link L hL := B.link L (h.mem_iff.2 hL)
  nodup_edge := ((h.flatten).map _).nodup_iff.1 B.nodup_edge
  nodup_start := ((h.flatten).map _).nodup_iff.1 B.nodup_start
  cover f hf hfree := by
    obtain ⟨L, hL, x, hx, rfl⟩ := B.cover f hf hfree
    exact ⟨L, h.mem_iff.1 hL, x, hx, rfl⟩

/-- Replacing a cycle by a cycle with the same edges and starting points. -/
def replaceHead {L : List C.OEdge} {rest : List (List C.OEdge)} (hcyc : B.cyc = L :: rest)
    (L' : List C.OEdge) (hne : L' ≠ []) (hfree : ∀ x ∈ L', C.IsEdge x.1 ∧ C.pair x.1 = x.1)
    (hl : CycChain C.Link L') (he : (L'.map Prod.fst).Perm (L.map Prod.fst))
    (hs : (L'.map C.startPt).Perm (L.map C.startPt))
    (hcov : ∀ x ∈ L, ∃ x' ∈ L', x'.1 = x.1) : C.Bdry where
  cyc := L' :: rest
  ne_nil M hM := by
    rcases List.mem_cons.1 hM with rfl | hM
    · exact hne
    · exact B.ne_nil M (by rw [hcyc]; exact List.mem_cons_of_mem _ hM)
  free M hM := by
    rcases List.mem_cons.1 hM with rfl | hM
    · exact hfree
    · exact B.free M (by rw [hcyc]; exact List.mem_cons_of_mem _ hM)
  link M hM := by
    rcases List.mem_cons.1 hM with rfl | hM
    · exact hl
    · exact B.link M (by rw [hcyc]; exact List.mem_cons_of_mem _ hM)
  nodup_edge := by
    have := B.nodup_edge
    rw [hcyc] at this
    simp only [List.flatten_cons, List.map_append] at this ⊢
    exact (he.append_right _).nodup_iff.2 this
  nodup_start := by
    have := B.nodup_start
    rw [hcyc] at this
    simp only [List.flatten_cons, List.map_append] at this ⊢
    exact (hs.append_right _).nodup_iff.2 this
  cover f hf hfr := by
    obtain ⟨M, hM, x, hx, rfl⟩ := B.cover f hf hfr
    rw [hcyc] at hM
    rcases List.mem_cons.1 hM with rfl | hM
    · obtain ⟨x', hx', he'⟩ := hcov x hx
      exact ⟨L', List.mem_cons_self, x', hx', he'⟩
    · exact ⟨M, List.mem_cons_of_mem _ hM, x, hx, rfl⟩

/-- Rotating a cycle. -/
def rotateHead {L : List C.OEdge} {rest : List (List C.OEdge)} (hcyc : B.cyc = L :: rest)
    (r : ℕ) : C.Bdry :=
  B.replaceHead hcyc (L.rotate r)
    (by
      have := B.ne_nil L (by rw [hcyc]; exact List.mem_cons_self)
      simpa using this)
    (fun x hx => B.free L (by rw [hcyc]; exact List.mem_cons_self) x (List.mem_rotate.1 hx))
    (C.cycChain_rotate (B.link L (by rw [hcyc]; exact List.mem_cons_self)) r)
    (by rw [List.map_rotate]; exact List.rotate_perm _ _)
    (by rw [List.map_rotate]; exact List.rotate_perm _ _)
    (fun x hx => ⟨x, List.mem_rotate.2 hx, rfl⟩)

theorem rotateHead_cyc {L : List C.OEdge} {rest : List (List C.OEdge)} (hcyc : B.cyc = L :: rest)
    (r : ℕ) : (B.rotateHead hcyc r).cyc = L.rotate r :: rest := rfl

/-- Reversing a cycle. -/
def revHead {L : List C.OEdge} {rest : List (List C.OEdge)} (hcyc : B.cyc = L :: rest) :
    C.Bdry :=
  have hL : L ∈ B.cyc := by rw [hcyc]; exact List.mem_cons_self
  B.replaceHead hcyc (C.revL L) (C.revL_ne_nil (B.ne_nil L hL))
    (fun x hx => by
      simp only [revL, List.mem_map, List.mem_reverse] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact B.free L hL y hy)
    (C.cycChain_revL (B.link L hL))
    (by
      simp only [revL, List.map_map]
      have : (Prod.fst ∘ C.revO) = Prod.fst := rfl
      rw [this, List.map_reverse]
      exact List.reverse_perm _)
    (by
      simp only [revL, List.map_map]
      have : (C.startPt ∘ C.revO) = C.endPt := funext C.startPt_revO
      rw [this, List.map_reverse, C.map_endPt (B.link L hL)]
      exact (List.reverse_perm _).trans (List.rotate_perm _ _))
    (fun x hx => ⟨C.revO x, List.mem_map.2 ⟨x, List.mem_reverse.2 hx, rfl⟩, rfl⟩)

theorem revHead_cyc {L : List C.OEdge} {rest : List (List C.OEdge)} (hcyc : B.cyc = L :: rest) :
    (B.revHead hcyc).cyc = C.revL L :: rest := rfl

end Bdry

end PolyComplex

end TopComb.Surface
