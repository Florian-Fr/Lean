module

public import TopComb.MW.Global.Cell
public import TopComb.MW.Global.Model

@[expose] public section

/-!
# The model of a cell given by the Ball Lemma

From `BallData K f σ` (the output of the Ball Lemma, `TopComb.MW.BallLemmaStmt`) this file builds:
* the **cell chart** `σ^× ≅ CubeProd (dims σ)` (the product of the annulus models `Λᵢ`), which
  carries `σ^×`, `N^× = ∏ Nᵢ`, `∏ int Nᵢ` and `∂σ^×` onto the closed unit ball, the closed ball of
  radius `½`, the open ball of radius `½` and the unit sphere (`cellChart_*`);
* the **transition** `T` from the disk parametrizations `gᵢ` to the cell chart, a homeomorphism of
  the closed unit ball onto the closed ball of radius `½`;
* the family `F = h ∘ f ∘ gᵢ` to which local disjunction is applied (`ballFamily`), proper and PL.
-/

namespace TopComb.MW

open Set Metric TopComb
open Finset (card)

variable {r : ℕ} {n : Fin r → ℕ}

/-! ### Norms on `CubeSp n` -/

theorem cubeSp_norm_le_iff {u : CubeSp n} {c : ℝ} (hc : 0 ≤ c) : ‖u‖ ≤ c ↔ ∀ i, ‖u i‖ ≤ c :=
  pi_norm_le_iff_of_nonneg hc

theorem cubeSp_norm_lt_iff {u : CubeSp n} {c : ℝ} (hc : 0 < c) : ‖u‖ < c ↔ ∀ i, ‖u i‖ < c :=
  pi_norm_lt_iff hc

theorem cubeSp_norm_eq_iff {u : CubeSp n} {c : ℝ} (hc : 0 < c) :
    ‖u‖ = c ↔ (∀ i, ‖u i‖ ≤ c) ∧ ∃ i, ‖u i‖ = c := by
  rw [← cubeSp_norm_le_iff hc.le]
  constructor
  · intro h
    refine ⟨h.le, ?_⟩
    by_contra hne
    push Not at hne
    have : ‖u‖ < c := (cubeSp_norm_lt_iff hc).2 fun i =>
      lt_of_le_of_ne ((cubeSp_norm_le_iff hc.le).1 h.le i) (hne i)
    linarith
  · rintro ⟨hle, i, hi⟩
    exact le_antisymm hle (hi ▸ norm_le_pi_norm u i)

variable {N d : ℕ} {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {σ : Fin r → Finset (Fin (N + 1))}

namespace BallData

variable (D : BallData K f σ)

/-- The disk `Nᵢ = σᵢ ∩ f⁻¹β`. -/
def Nset (i : Fin r) : Set (Fin (N + 1) → ℝ) := {x | x ∈ face (σ i) ∧ f x ∈ D.β}

/-- The cell chart `σ^× → CubeProd (dims σ)`. -/
def chart (x : Fin r → Fin (N + 1) → ℝ) : CubeSp (dims σ) := fun i => D.Λ i (x i)

/-- Its inverse. -/
def chart' (u : CubeSp (dims σ)) : Fin r → Fin (N + 1) → ℝ := fun i => D.Λ' i (u i)

theorem chart_mapsTo : MapsTo D.chart (cellSet σ) (closedBall 0 1) := fun _ hx =>
  mem_closedBall_zero_iff.2 ((cubeSp_norm_le_iff zero_le_one).2 fun i =>
    mem_closedBall_zero_iff.1 (D.Λ_mapsTo i (hx i)))

theorem chart'_mapsTo : MapsTo D.chart' (closedBall 0 1) (cellSet σ) := fun _ hu i =>
  D.Λ'_mapsTo i (mem_closedBall_zero_iff.2
    ((cubeSp_norm_le_iff zero_le_one).1 (mem_closedBall_zero_iff.1 hu) i))

theorem chart'_chart {x} (hx : x ∈ cellSet σ) : D.chart' (D.chart x) = x :=
  funext fun i => D.Λ'_Λ i (x i) (hx i)

theorem chart_chart' {u} (hu : u ∈ closedBall (0 : CubeSp (dims σ)) 1) : D.chart (D.chart' u) = u :=
  funext fun i => D.Λ_Λ' i (u i) (mem_closedBall_zero_iff.2
    ((cubeSp_norm_le_iff zero_le_one).1 (mem_closedBall_zero_iff.1 hu) i))

theorem continuousOn_chart : ContinuousOn D.chart (cellSet σ) :=
  continuousOn_pi.2 fun i => (D.Λ_cont i).comp (continuous_apply i).continuousOn fun _ hx => hx i

theorem continuousOn_chart' : ContinuousOn D.chart' (closedBall 0 1) :=
  continuousOn_pi.2 fun i => (D.Λ'_cont i).comp (continuous_apply i).continuousOn fun _ hu =>
    mem_closedBall_zero_iff.2 ((cubeSp_norm_le_iff zero_le_one).1 (mem_closedBall_zero_iff.1 hu) i)

theorem norm_chart_le_half_iff {x} (hx : x ∈ cellSet σ) :
    ‖D.chart x‖ ≤ 1 / 2 ↔ ∀ i, x i ∈ D.Nset i := by
  rw [cubeSp_norm_le_iff (by norm_num)]
  exact forall_congr' fun i => (D.Λ_le i (x i) (hx i)).trans ⟨fun h => ⟨hx i, h⟩, fun h => h.2⟩

theorem norm_chart_lt_half_iff {x} (hx : x ∈ cellSet σ) :
    ‖D.chart x‖ < 1 / 2 ↔ ∀ i, f (x i) ∈ interior D.β := by
  rw [cubeSp_norm_lt_iff (by norm_num)]
  exact forall_congr' fun i => D.Λ_lt i (x i) (hx i)

theorem norm_chart_eq_one_iff {x} (hx : x ∈ cellSet σ) :
    ‖D.chart x‖ = 1 ↔ ∃ i, x i ∉ openFace (σ i) := by
  rw [cubeSp_norm_eq_iff zero_lt_one]
  refine ⟨fun h => ?_, fun ⟨i, hi⟩ => ⟨fun j => mem_closedBall_zero_iff.1 (D.Λ_mapsTo j (hx j)),
    i, (D.Λ_one i (x i) (hx i)).2 hi⟩⟩
  obtain ⟨-, i, hi⟩ := h
  exact ⟨i, (D.Λ_one i (x i) (hx i)).1 hi⟩

/-- The family `Fᵢ = h ∘ f ∘ gᵢ : [-1,1]^{nᵢ} → [-1,1]^d`. -/
def family : CubeFamily r d (dims σ) := fun i u => D.h (f (D.g i u))

theorem family_isProper (hf : ∀ i, ContinuousOn f (face (σ i))) : IsProperFamily D.family := by
  intro i
  have hgN : MapsTo (D.g i) (Cube (dims σ i)) (D.Nset i) := D.g_mapsTo i
  refine ⟨D.h_cont.comp ((hf i).comp (D.g_cont i) fun u hu => (hgN hu).1)
    fun u hu => (hgN hu).2, fun u hu => D.h_mapsTo (hgN hu).2, fun u hu => ?_⟩
  have h1 : ‖D.h (f (D.g i u))‖ ≤ 1 := mem_closedBall_zero_iff.1 (D.h_mapsTo (hgN hu).2)
  have h2 := D.h_lt _ (hgN hu).2
  have h3 := D.g_lt i u hu
  have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
  simp only [family, mem_sphere_zero_iff_norm]
  constructor
  · intro h; by_contra hne
    have : ‖u‖ < 1 := lt_of_le_of_ne hu1 hne
    have := h2.2 (h3.1 this); linarith
  · intro h; by_contra hne
    have : ‖D.h (f (D.g i u))‖ < 1 := lt_of_le_of_ne h1 hne
    have := h3.2 (h2.1 this); linarith

/-- The transition from the disk parametrizations to the cell chart. -/
def trans (v : CubeSp (dims σ)) : CubeSp (dims σ) := fun i => D.Λ i (D.g i (v i))

/-- Its inverse. -/
def trans' (u : CubeSp (dims σ)) : CubeSp (dims σ) := fun i => D.g' i (D.Λ' i (u i))

theorem mem_cube_of_mem_closedBall {v : CubeSp (dims σ)} {c : ℝ} (hc : 0 ≤ c)
    (hv : v ∈ closedBall (0 : CubeSp (dims σ)) c) (i : Fin r) : ‖v i‖ ≤ c :=
  (cubeSp_norm_le_iff hc).1 (mem_closedBall_zero_iff.1 hv) i

theorem g_mem_face {i : Fin r} {u} (hu : u ∈ Cube (dims σ i)) : D.g i u ∈ face (σ i) :=
  (D.g_mapsTo i hu).1

theorem trans_mapsTo : MapsTo D.trans (closedBall 0 1) (closedBall 0 (1 / 2)) := fun v hv =>
  mem_closedBall_zero_iff.2 ((cubeSp_norm_le_iff (by norm_num)).2 fun i =>
    (D.Λ_le i _ (D.g_mem_face (mem_closedBall_zero_iff.2 (mem_cube_of_mem_closedBall
      zero_le_one hv i)))).2 (D.g_mapsTo i (mem_closedBall_zero_iff.2
        (mem_cube_of_mem_closedBall zero_le_one hv i))).2)

theorem Λ'_mem_Nset {i : Fin r} {u : Fin (dims σ i) → ℝ} (hu : ‖u‖ ≤ 1 / 2) :
    D.Λ' i u ∈ D.Nset i := by
  have hu1 : u ∈ Cube (dims σ i) := mem_closedBall_zero_iff.2 (by linarith)
  have hx := D.Λ'_mapsTo i hu1
  refine ⟨hx, (D.Λ_le i _ hx).1 ?_⟩
  rw [D.Λ_Λ' i u hu1]; exact hu

theorem trans'_mapsTo : MapsTo D.trans' (closedBall 0 (1 / 2)) (closedBall 0 1) := fun u hu =>
  mem_closedBall_zero_iff.2 ((cubeSp_norm_le_iff zero_le_one).2 fun i =>
    mem_closedBall_zero_iff.1 (D.g'_mapsTo i (D.Λ'_mem_Nset
      (mem_cube_of_mem_closedBall (by norm_num) hu i))))

theorem trans'_trans {v} (hv : v ∈ closedBall (0 : CubeSp (dims σ)) 1) : D.trans' (D.trans v) = v := by
  funext i
  have hvi : v i ∈ Cube (dims σ i) := mem_closedBall_zero_iff.2 (mem_cube_of_mem_closedBall zero_le_one hv i)
  simp only [trans', trans, D.Λ'_Λ i _ (D.g_mem_face hvi), D.g'_g i _ hvi]

theorem trans_trans' {u} (hu : u ∈ closedBall (0 : CubeSp (dims σ)) (1 / 2)) :
    D.trans (D.trans' u) = u := by
  funext i
  have hN := D.Λ'_mem_Nset (mem_cube_of_mem_closedBall (by norm_num) hu i)
  have hu1 : u i ∈ Cube (dims σ i) := mem_closedBall_zero_iff.2 (by
    linarith [mem_cube_of_mem_closedBall (by norm_num) hu i])
  simp only [trans', trans, D.g_g' i _ hN.1 hN.2, D.Λ_Λ' i _ hu1]

theorem chart'_trans {v} (hv : v ∈ closedBall (0 : CubeSp (dims σ)) 1) :
    D.chart' (D.trans v) = fun i => D.g i (v i) := by
  funext i
  have hvi : v i ∈ Cube (dims σ i) := mem_closedBall_zero_iff.2 (mem_cube_of_mem_closedBall zero_le_one hv i)
  exact D.Λ'_Λ i _ (D.g_mem_face hvi)

theorem continuousOn_trans : ContinuousOn D.trans (closedBall 0 1) :=
  continuousOn_pi.2 fun i => (D.Λ_cont i).comp ((D.g_cont i).comp (continuous_apply i).continuousOn
    fun _ hv => mem_closedBall_zero_iff.2 (mem_cube_of_mem_closedBall zero_le_one hv i))
    fun _ hv => D.g_mem_face (mem_closedBall_zero_iff.2 (mem_cube_of_mem_closedBall zero_le_one hv i))

theorem continuousOn_trans' : ContinuousOn D.trans' (closedBall 0 (1 / 2)) :=
  continuousOn_pi.2 fun i => (D.g'_cont i).comp ((D.Λ'_cont i).comp (continuous_apply i).continuousOn
    fun _ hu => mem_closedBall_zero_iff.2 (by
      linarith [mem_cube_of_mem_closedBall (by norm_num) hu i]))
    fun _ hu => D.Λ'_mem_Nset (mem_cube_of_mem_closedBall (by norm_num) hu i)

theorem trans_mem_sphere {v} (hv : v ∈ sphere (0 : CubeSp (dims σ)) 1) :
    D.trans v ∈ sphere (0 : CubeSp (dims σ)) (1 / 2) := by
  have hvb := sphere_subset_closedBall hv
  rw [mem_sphere_zero_iff_norm, cubeSp_norm_eq_iff (by norm_num)]
  refine ⟨fun i => mem_closedBall_zero_iff.1 ((cubeSp_norm_le_iff (by norm_num)).1
    (mem_closedBall_zero_iff.1 (D.trans_mapsTo hvb)) i |> mem_closedBall_zero_iff.2), ?_⟩
  obtain ⟨-, i, hi⟩ := (cubeSp_norm_eq_iff zero_lt_one).1 (mem_sphere_zero_iff_norm.1 hv)
  have hvi : v i ∈ Cube (dims σ i) := mem_closedBall_zero_iff.2 hi.le
  refine ⟨i, le_antisymm ((D.Λ_le i _ (D.g_mem_face hvi)).2 (D.g_mapsTo i hvi).2) ?_⟩
  by_contra hlt
  push Not at hlt
  have := (D.g_lt i _ hvi).2 ((D.Λ_lt i _ (D.g_mem_face hvi)).1 hlt)
  linarith

theorem trans'_mem_sphere {u} (hu : u ∈ sphere (0 : CubeSp (dims σ)) (1 / 2)) :
    D.trans' u ∈ sphere (0 : CubeSp (dims σ)) 1 := by
  have hub := sphere_subset_closedBall hu
  have h1 := D.trans'_mapsTo hub
  rw [mem_sphere_zero_iff_norm]
  refine le_antisymm (mem_closedBall_zero_iff.1 h1) ?_
  by_contra hlt
  push Not at hlt
  have := D.trans_mem_sphere (v := D.trans' u)
  have hu' : ‖D.trans (D.trans' u)‖ < 1 / 2 := by
    rw [cubeSp_norm_lt_iff (by norm_num)]
    intro i
    have hvi : D.trans' u i ∈ Cube (dims σ i) := mem_closedBall_zero_iff.2
      (mem_cube_of_mem_closedBall zero_le_one h1 i)
    have hlt' : ‖D.trans' u i‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm _ i) hlt
    exact (D.Λ_lt i _ (D.g_mem_face hvi)).2 ((D.g_lt i _ hvi).1 hlt')
  rw [D.trans_trans' hub, mem_sphere_zero_iff_norm.1 hu] at hu'
  linarith

end BallData

end TopComb.MW
