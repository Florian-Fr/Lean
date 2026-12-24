module

public import TopComb.EquivariantHomotopy.HomotopyRep.PairJoin
public import TopComb.EquivariantHomotopy.HomotopyRep.WeakCells

/-!
# The cells of a join

The cells of the join of two complexes are the cells `a` of `X`, the cells `b` of `Y`, and for
each pair the cell `a * b` of dimension `dim a + dim b + 1`. With the weak topology of these
cells the join is a complex, for a group acting cellularly on both factors a complex with a
cellular action.
-/

@[expose] public section

noncomputable section

open Set Topology Metric
open scoped unitInterval Pointwise

universe u

namespace TopComb

/-! ### Coordinates of the disk of a join cell -/

namespace JoinDisk

variable {p q : ℕ}

theorem forall_iff {P : ℝ → Prop} (z : Fin (p + 1 + q) → ℝ) : (∀ k, P (z k)) ↔
    (∀ k : Fin p, P (z (Fin.castAdd q (Fin.castAdd 1 k)))) ∧
      P (z (Fin.castAdd q (Fin.natAdd p 0))) ∧ ∀ k : Fin q, P (z (Fin.natAdd (p + 1) k)) := by
  refine ⟨fun h => ⟨fun _ => h _, h _, fun _ => h _⟩, fun ⟨h₁, h₂, h₃⟩ => ?_⟩
  refine Fin.addCases (Fin.addCases h₁ fun k => ?_) h₃
  rw [Subsingleton.elim k 0]
  exact h₂

/-- The first coordinates. -/
def left (z : CubeDisk (p + 1 + q)) : CubeDisk p :=
  ⟨fun k => z.1 (Fin.castAdd q (Fin.castAdd 1 k)), mem_closedBall_zero_iff.mpr
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ =>
      (norm_le_pi_norm z.1 _).trans z.norm_le_one)⟩

/-- The last coordinates. -/
def right (z : CubeDisk (p + 1 + q)) : CubeDisk q :=
  ⟨fun k => z.1 (Fin.natAdd (p + 1) k), mem_closedBall_zero_iff.mpr
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ =>
      (norm_le_pi_norm z.1 _).trans z.norm_le_one)⟩

/-- The middle coordinate. -/
def mid (z : CubeDisk (p + 1 + q)) : ℝ := z.1 (Fin.castAdd q (Fin.natAdd p 0))

theorem abs_mid_le (z : CubeDisk (p + 1 + q)) : |mid z| ≤ 1 :=
  (norm_le_pi_norm z.1 _).trans z.norm_le_one

/-- The middle coordinate, moved to the unit interval. -/
def weight (z : CubeDisk (p + 1 + q)) : I :=
  ⟨(1 + mid z) / 2, by have := abs_le.mp (abs_mid_le z); constructor <;> linarith⟩

theorem continuous_coord {n : ℕ} (k : Fin n) : Continuous fun z : CubeDisk n => z.1 k :=
  (continuous_apply k).comp continuous_subtype_val

theorem continuous_left : Continuous (left : CubeDisk (p + 1 + q) → CubeDisk p) := by
  unfold left
  exact Continuous.subtype_mk (continuous_pi fun _ => continuous_coord _) _

theorem continuous_right : Continuous (right : CubeDisk (p + 1 + q) → CubeDisk q) := by
  unfold right
  exact Continuous.subtype_mk (continuous_pi fun _ => continuous_coord _) _

theorem continuous_weight : Continuous (weight : CubeDisk (p + 1 + q) → I) := by
  unfold weight mid
  exact Continuous.subtype_mk ((continuous_const.add (continuous_coord _)).div_const 2) _

theorem norm_lt_one_iff (z : CubeDisk (p + 1 + q)) :
    ‖z.1‖ < 1 ↔ ‖(left z).1‖ < 1 ∧ |mid z| < 1 ∧ ‖(right z).1‖ < 1 := by
  rw [pi_norm_lt_iff zero_lt_one, pi_norm_lt_iff zero_lt_one, pi_norm_lt_iff zero_lt_one]
  exact forall_iff (P := fun r => ‖r‖ < 1) z.1

theorem ext {z w : CubeDisk (p + 1 + q)} (h₁ : left z = left w) (h₂ : weight z = weight w)
    (h₃ : right z = right w) : z = w := by
  refine Subtype.ext (sub_eq_zero.mp (funext ((forall_iff (P := (· = 0)) (z.1 - w.1)).mpr
    ⟨fun k => ?_, ?_, fun k => ?_⟩)))
  · exact sub_eq_zero.mpr (congrFun (congrArg Subtype.val h₁) k)
  · have h : (1 + mid z) / 2 = (1 + mid w) / 2 := congrArg Subtype.val h₂
    exact sub_eq_zero.mpr (show mid z = mid w by linarith)
  · exact sub_eq_zero.mpr (congrFun (congrArg Subtype.val h₃) k)

theorem exists_coords (x : CubeDisk p) (t : I) (y : CubeDisk q) :
    ∃ z : CubeDisk (p + 1 + q), left z = x ∧ weight z = t ∧ right z = y := by
  let z : Fin (p + 1 + q) → ℝ := Fin.addCases (Fin.addCases x.1 fun _ => 2 * t - 1) y.1
  have h₁ (k : Fin p) : z (Fin.castAdd q (Fin.castAdd 1 k)) = x.1 k := by simp [z]
  have h₂ : z (Fin.castAdd q (Fin.natAdd p 0)) = 2 * t - 1 := by simp only [z, Fin.addCases_left,
    Fin.addCases_right]
  have h₃ (k : Fin q) : z (Fin.natAdd (p + 1) k) = y.1 k := by simp [z]
  have hz : z ∈ closedBall (0 : Fin (p + 1 + q) → ℝ) 1 := by
    refine mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr
      ((forall_iff (P := fun r => ‖r‖ ≤ 1) z).mpr ⟨fun k => ?_, ?_, fun k => ?_⟩))
    · rw [h₁]
      exact (norm_le_pi_norm x.1 k).trans x.norm_le_one
    · rw [h₂, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [t.2.1, t.2.2]
    · rw [h₃]
      exact (norm_le_pi_norm y.1 k).trans y.norm_le_one
  refine ⟨⟨z, hz⟩, Subtype.ext (funext h₁), Subtype.ext ?_, Subtype.ext (funext h₃)⟩
  change (1 + z _) / 2 = _
  rw [h₂]
  ring

theorem weight_mem {z : CubeDisk (p + 1 + q)} (h : |mid z| < 1) :
    0 < weight z ∧ weight z < 1 := by
  have := abs_lt.mp h
  constructor
  · change (0 : ℝ) < (1 + mid z) / 2
    linarith
  · change (1 + mid z) / 2 < (1 : ℝ)
    linarith

theorem abs_mid_lt {z : CubeDisk (p + 1 + q)} (h : 0 < weight z) (h' : weight z < 1) :
    |mid z| < 1 := by
  change (0 : ℝ) < (1 + mid z) / 2 at h
  change (1 + mid z) / 2 < (1 : ℝ) at h'
  exact abs_lt.mpr (by constructor <;> linarith)

end JoinDisk

/-! ### The system of cells of a join -/

namespace PairJoin

section Inclusions

variable (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]

/-- The inclusion of the first factor. -/
def inl : C(X, PairJoin X Y) where
  toFun x := ⟨1, fun _ => x, fun h => (lt_irrefl _ h).elim⟩
  continuous_toFun := continuous_of continuous_const continuous_subtype_val
    (continuous_iff_continuousAt.mpr fun w => (lt_irrefl _ w.2).elim)

/-- The inclusion of the second factor. -/
def inr : C(Y, PairJoin X Y) where
  toFun y := ⟨0, fun h => (lt_irrefl _ h).elim, fun _ => y⟩
  continuous_toFun := continuous_of continuous_const
    (continuous_iff_continuousAt.mpr fun w => (lt_irrefl _ w.2).elim) continuous_subtype_val

end Inclusions

variable {X Y : Type*}

theorem fst_congr {p q : PairJoin X Y} (h : p = q) (hp : 0 < p.wt) (hq : 0 < q.wt) :
    p.fst hp = q.fst hq := by subst h; rfl

theorem snd_congr {p q : PairJoin X Y} (h : p = q) (hp : p.wt < 1) (hq : q.wt < 1) :
    p.snd hp = q.snd hq := by subst h; rfl

end PairJoin

namespace CellSystem

open PairJoin

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (S : CellSystem X)
  (R : CellSystem Y)

/-- The characteristic map of the join of two cells. -/
def joinChr (a : S.Cell) (b : R.Cell) :
    C(CubeDisk (S.dim a + 1 + R.dim b), PairJoin X Y) where
  toFun z := mk' (S.chr a (JoinDisk.left z)) (R.chr b (JoinDisk.right z)) (JoinDisk.weight z)
  continuous_toFun := continuous_mk'.comp
    (((S.chr a).continuous.comp JoinDisk.continuous_left).prodMk
      (((R.chr b).continuous.comp JoinDisk.continuous_right).prodMk JoinDisk.continuous_weight))

theorem joinChr_boundary {a : S.Cell} {b : R.Cell} {z : CubeDisk (S.dim a + 1 + R.dim b)}
    (hz : ‖z.1‖ = 1) : joinChr S R a b z ∈ range ((inl X Y).comp (S.chr a)) ∨
      joinChr S R a b z ∈ range ((inr X Y).comp (R.chr b)) ∨
      ‖(JoinDisk.left z).1‖ = 1 ∨ ‖(JoinDisk.right z).1‖ = 1 := by
  by_cases h₀ : 0 < JoinDisk.weight z
  · by_cases h₁ : JoinDisk.weight z < 1
    · right; right
      by_contra! h
      exact hz.not_lt ((JoinDisk.norm_lt_one_iff z).mpr ⟨(JoinDisk.left z).norm_le_one.lt_of_ne h.1,
        JoinDisk.abs_mid_lt h₀ h₁, (JoinDisk.right z).norm_le_one.lt_of_ne h.2⟩)
    · left
      exact ⟨JoinDisk.left z, PairJoin.ext (le_antisymm (not_lt.mp h₁) unitInterval.le_one')
        (fun _ _ => rfl) fun h _ => (lt_irrefl _ h).elim⟩
  · right; left
    exact ⟨JoinDisk.right z, PairJoin.ext (le_antisymm unitInterval.nonneg' (not_lt.mp h₀))
      (fun h _ => (lt_irrefl _ h).elim) fun _ _ => rfl⟩

/-- The system of cells of the join of two systems of cells. -/
def join : CellSystem (PairJoin X Y) where
  Cell := S.Cell ⊕ R.Cell ⊕ S.Cell × R.Cell
  dim := Sum.elim S.dim (Sum.elim R.dim fun c => S.dim c.1 + 1 + R.dim c.2)
  chr
    | .inl a => (inl X Y).comp (S.chr a)
    | .inr (.inl b) => (inr X Y).comp (R.chr b)
    | .inr (.inr (a, b)) => joinChr S R a b
  eq_of_chr_eq := by
    rintro (a | b | ⟨a, b⟩) (a' | b' | ⟨a', b'⟩) x y hx hy h
    · rw [S.eq_of_chr_eq hx hy (fst_congr h zero_lt_one zero_lt_one)]
    · exact (one_ne_zero (congrArg PairJoin.wt h)).elim
    · exact ((JoinDisk.weight_mem ((JoinDisk.norm_lt_one_iff y).mp hy).2.1).2.ne
        (congrArg PairJoin.wt h).symm).elim
    · exact (zero_ne_one (congrArg PairJoin.wt h)).elim
    · rw [R.eq_of_chr_eq hx hy (snd_congr h zero_lt_one zero_lt_one)]
    · exact ((JoinDisk.weight_mem ((JoinDisk.norm_lt_one_iff y).mp hy).2.1).1.ne
        (congrArg PairJoin.wt h)).elim
    · exact ((JoinDisk.weight_mem ((JoinDisk.norm_lt_one_iff x).mp hx).2.1).2.ne
        (congrArg PairJoin.wt h)).elim
    · exact ((JoinDisk.weight_mem ((JoinDisk.norm_lt_one_iff x).mp hx).2.1).1.ne
        (congrArg PairJoin.wt h).symm).elim
    · have hx' := (JoinDisk.norm_lt_one_iff x).mp hx
      have hy' := (JoinDisk.norm_lt_one_iff y).mp hy
      have wx := JoinDisk.weight_mem hx'.2.1
      have wy := JoinDisk.weight_mem hy'.2.1
      have h₁ : a = a' := S.eq_of_chr_eq hx'.1 hy'.1 (fst_congr h wx.1 wy.1)
      have h₂ : b = b' := R.eq_of_chr_eq hx'.2.2 hy'.2.2 (snd_congr h wx.2 wy.2)
      rw [h₁, h₂]
  chr_injOn := by
    rintro (a | b | ⟨a, b⟩) x y hx hy h
    · exact S.chr_injOn hx hy (fst_congr h zero_lt_one zero_lt_one)
    · exact R.chr_injOn hx hy (snd_congr h zero_lt_one zero_lt_one)
    · have hx' := (JoinDisk.norm_lt_one_iff x).mp hx
      have hy' := (JoinDisk.norm_lt_one_iff y).mp hy
      have wx := JoinDisk.weight_mem hx'.2.1
      have wy := JoinDisk.weight_mem hy'.2.1
      exact JoinDisk.ext (S.chr_injOn hx'.1 hy'.1 (fst_congr h wx.1 wy.1))
        (congrArg PairJoin.wt h) (R.chr_injOn hx'.2.2 hy'.2.2 (snd_congr h wx.2 wy.2))
  boundary := by
    rintro (a | b | ⟨a, b⟩)
    · obtain ⟨F, hF, h⟩ := S.boundary a
      refine ⟨Sum.inl '' F, hF.image _, fun x hx => ?_⟩
      obtain ⟨d, hd, hda, y, hy⟩ := h x hx
      exact ⟨.inl d, ⟨d, hd, rfl⟩, hda, y, congrArg (inl X Y) hy⟩
    · obtain ⟨F, hF, h⟩ := R.boundary b
      refine ⟨(fun d => .inr (.inl d)) '' F, hF.image _, fun x hx => ?_⟩
      obtain ⟨d, hd, hda, y, hy⟩ := h x hx
      exact ⟨.inr (.inl d), ⟨d, hd, rfl⟩, hda, y, congrArg (inr X Y) hy⟩
    · obtain ⟨F, hF, h⟩ := S.boundary a
      obtain ⟨E, hE, h'⟩ := R.boundary b
      refine ⟨{.inl a, .inr (.inl b)} ∪ ((fun d => .inr (.inr (d, b))) '' F ∪
        (fun d => .inr (.inr (a, d))) '' E), (toFinite _).union ((hF.image _).union (hE.image _)),
        fun z hz => ?_⟩
      rcases joinChr_boundary S R hz with ⟨x, hx⟩ | ⟨y, hy⟩ | hx | hy
      · exact ⟨.inl a, .inl (.inl rfl), show S.dim a < S.dim a + 1 + R.dim b by omega, x, hx⟩
      · exact ⟨.inr (.inl b), .inl (.inr rfl), show R.dim b < S.dim a + 1 + R.dim b by omega,
          y, hy⟩
      · obtain ⟨d, hd, hda, x, hx⟩ := h _ hx
        obtain ⟨w, hw₁, hw₂, hw₃⟩ := JoinDisk.exists_coords x (JoinDisk.weight z)
          (JoinDisk.right z)
        refine ⟨.inr (.inr (d, b)), .inr (.inl ⟨d, hd, rfl⟩),
          show S.dim d + 1 + R.dim b < S.dim a + 1 + R.dim b by omega, w, ?_⟩
        change mk' _ _ _ = mk' _ _ _
        rw [hw₁, hw₂, hw₃, hx]
      · obtain ⟨d, hd, hda, y, hy⟩ := h' _ hy
        obtain ⟨w, hw₁, hw₂, hw₃⟩ := JoinDisk.exists_coords (JoinDisk.left z)
          (JoinDisk.weight z) y
        refine ⟨.inr (.inr (a, d)), .inr (.inr ⟨d, hd, rfl⟩),
          show S.dim a + 1 + R.dim d < S.dim a + 1 + R.dim b by omega, w, ?_⟩
        change mk' _ _ _ = mk' _ _ _
        rw [hw₁, hw₂, hw₃, hy]
  cover p := by
    by_cases h₀ : 0 < p.wt
    · obtain ⟨a, x, hx⟩ := S.cover (p.fst h₀)
      by_cases h₁ : p.wt < 1
      · obtain ⟨b, y, hy⟩ := R.cover (p.snd h₁)
        obtain ⟨w, hw₁, hw₂, hw₃⟩ := JoinDisk.exists_coords x p.wt y
        refine ⟨.inr (.inr (a, b)), w, PairJoin.ext hw₂ (fun _ _ => ?_) fun _ _ => ?_⟩
        · exact (congrArg _ hw₁).trans hx
        · exact (congrArg _ hw₃).trans hy
      · exact ⟨.inl a, x, PairJoin.ext (le_antisymm (not_lt.mp h₁) unitInterval.le_one')
          (fun _ _ => hx) fun h _ => (lt_irrefl _ h).elim⟩
    · have h₁ : p.wt < 1 := lt_of_le_of_lt (not_lt.mp h₀) zero_lt_one
      obtain ⟨b, y, hy⟩ := R.cover (p.snd h₁)
      exact ⟨.inr (.inl b), y, PairJoin.ext (le_antisymm unitInterval.nonneg' (not_lt.mp h₀))
        (fun h _ => (lt_irrefl _ h).elim) fun _ _ => hy⟩

end CellSystem

end TopComb
