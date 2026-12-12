module

public import Youden.CoverDefs
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-! # Deletion and restriction for strict sign patterns of a central arrangement -/

noncomputable section

namespace Youden.Cover

open Set Filter Topology Metric

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Extend the positive index set by the chosen sign of the last functional. -/
private def lift (b : Bool) (A : Finset (Fin n)) : Finset (Fin (n+1)) :=
  if b then insert (Fin.last n) (A.map Fin.castSuccEmb) else A.map Fin.castSuccEmb

@[simp] private theorem mem_lift_cast (b : Bool) (A : Finset (Fin n)) (i : Fin n) :
    i.castSucc ∈ lift b A ↔ i ∈ A := by
  cases b <;> simp [lift, Fin.castSucc_ne_last]

@[simp] private theorem mem_lift_last (b : Bool) (A : Finset (Fin n)) :
    Fin.last n ∈ lift b A ↔ b = true := by
  cases b <;> simp [lift, Fin.castSucc_ne_last]

private theorem lift_injective (b : Bool) : Function.Injective (lift (n:=n) b) := by
  intro A B h
  ext i
  rw [← mem_lift_cast b A i,h,mem_lift_cast]

private theorem lift_cases (B : Finset (Fin (n+1))) :
    ∃ b A, lift b A=B := by
  let A := Finset.univ.filter (fun i : Fin n => i.castSucc ∈ B)
  refine ⟨decide (Fin.last n ∈ B),A,?_⟩
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp [A]

private def cell (f : Fin n → Module.Dual ℝ E) (A : Finset (Fin n)) (v : E) : Prop :=
  ∀ i, if i ∈ A then 0 < f i v else f i v < 0

private theorem strict_iff {f : Fin n → Module.Dual ℝ E} {A : Finset (Fin n)} :
    StrictSeparation f A ↔ ∃ v, cell f A v := by
  constructor
  · rintro ⟨v,hp,hn⟩
    exact ⟨v,fun i => by split <;> rename_i h; exacts [hp i h, hn i h]⟩
  · rintro ⟨v,h⟩
    exact ⟨v,fun i hi => by simpa [hi] using h i, fun i hi => by simpa [hi] using h i⟩

private theorem strict_lift (f : Fin (n+1) → Module.Dual ℝ E) (b : Bool) (A : Finset (Fin n)) :
    StrictSeparation f (lift b A) ↔
      ∃ v, cell (initial f) A v ∧ (if b then 0 < f (Fin.last n) v else f (Fin.last n) v < 0) := by
  rw [strict_iff]
  apply exists_congr
  intro v
  constructor
  · intro h
    refine ⟨fun i => by simpa [initial] using h i.castSucc, ?_⟩
    simpa only [mem_lift_last] using h (Fin.last n)
  · rintro ⟨h,s⟩ i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [mem_lift_last] using s
    · simpa only [mem_lift_cast, initial] using h j

private theorem positive_combination {f : Fin n → Module.Dual ℝ E} {A : Finset (Fin n)}
    {u v : E} (hu : cell f A u) (hv : cell f A v) {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    cell f A (a • u + b • v) := by
  intro i
  simp only [map_add, map_smul, smul_eq_mul]
  by_cases hi : i ∈ A
  · simp only [hi, ite_true]
    exact add_pos (mul_pos ha (by simpa [hi] using hu i)) (mul_pos hb (by simpa [hi] using hv i))
  · simp only [hi, ite_false]
    exact add_neg (mul_neg_of_pos_of_neg ha (by simpa [hi] using hu i))
      (mul_neg_of_pos_of_neg hb (by simpa [hi] using hv i))

/-- On a line through a strictly labeled point all the old inequalities hold
throughout an interval about zero. Only the real line bears a topology here. -/
private theorem small_moves {f : Fin n → Module.Dual ℝ E} {A : Finset (Fin n)} {v : E}
    (h : cell f A v) (w : E) : ∃ ε : ℝ, 0<ε ∧ ∀ s : ℝ, |s|<ε → cell f A (v+s•w) := by
  have ev : ∀ᶠ s : ℝ in 𝓝 0, cell f A (v+s•w) := by
    change ∀ᶠ s : ℝ in 𝓝 0, ∀ i, if i ∈ A then 0 < f i (v+s•w) else f i (v+s•w) < 0
    apply eventually_all.mpr
    intro i
    have cont : Continuous (fun s : ℝ => f i v + s * f i w) := continuous_const.add (continuous_id.mul continuous_const)
    by_cases hi : i ∈ A
    · simp only [hi, ite_true, map_add, map_smul, smul_eq_mul]
      change {s : ℝ | 0 < f i v + s * f i w} ∈ 𝓝 0
      exact (isOpen_lt continuous_const cont).mem_nhds (show 0 < f i v + (0:ℝ)*f i w by simpa [hi] using h i)
    · simp only [hi, ite_false, map_add, map_smul, smul_eq_mul]
      change {s : ℝ | f i v + s * f i w < 0} ∈ 𝓝 0
      exact (isOpen_lt cont continuous_const).mem_nhds (show f i v + (0:ℝ)*f i w < 0 by simpa [hi] using h i)
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp ev
  exact ⟨ε,hε,fun s hs => sub (by simpa only [mem_ball,Real.dist_eq,sub_zero] using hs)⟩

private theorem both_of_boundary {f : Fin (n+1) → Module.Dual ℝ E} {A : Finset (Fin n)}
    (hn : f (Fin.last n) ≠ 0) {v : E} (hv : cell (initial f) A v) (zero : f (Fin.last n) v=0) :
    StrictSeparation f (lift true A) ∧ StrictSeparation f (lift false A) := by
  obtain ⟨w,hw⟩ : ∃ w, f (Fin.last n) w ≠ 0 := by
    by_contra! h
    exact hn (LinearMap.ext h)
  let w' := (f (Fin.last n) w)⁻¹ • w
  have unit : f (Fin.last n) w'=1 := by simp [w',hw]
  obtain ⟨ε,hε,move⟩ := small_moves hv w'
  have hhalf := half_pos hε
  have hs : |ε/2|<ε := by rw [abs_of_pos hhalf]; linarith
  constructor
  · apply (strict_lift f true A).mpr
    exact ⟨v+(ε/2)•w',move _ hs,by simpa [zero,unit] using hhalf⟩
  · apply (strict_lift f false A).mpr
    exact ⟨v+(-(ε/2))•w', move _ (by simpa only [abs_neg] using hs),by simpa [zero,unit] using neg_lt_zero.mpr hhalf⟩

private theorem either_iff (f : Fin (n+1) → Module.Dual ℝ E) (A : Finset (Fin n))
    (hn : f (Fin.last n) ≠ 0) :
    StrictSeparation f (lift true A) ∨ StrictSeparation f (lift false A) ↔ StrictSeparation (initial f) A := by
  constructor
  · rintro (h | h)
    · obtain ⟨v,hv,_⟩ := (strict_lift f true A).mp h
      exact strict_iff.mpr ⟨v,hv⟩
    · obtain ⟨v,hv,_⟩ := (strict_lift f false A).mp h
      exact strict_iff.mpr ⟨v,hv⟩
  · intro h
    obtain ⟨v,hv⟩ := strict_iff.mp h
    rcases lt_trichotomy (f (Fin.last n) v) 0 with a | b | c
    · exact Or.inr ((strict_lift f false A).mpr ⟨v,hv,a⟩)
    · exact Or.inl (both_of_boundary hn hv b).1
    · exact Or.inl ((strict_lift f true A).mpr ⟨v,hv,c⟩)

private theorem both_iff (f : Fin (n+1) → Module.Dual ℝ E) (A : Finset (Fin n)) (hn : f (Fin.last n) ≠ 0) :
    StrictSeparation f (lift true A) ∧ StrictSeparation f (lift false A) ↔ StrictSeparation (restrict f) A := by
  constructor
  · rintro ⟨yes,no⟩
    obtain ⟨u,hu,pos⟩ := (strict_lift f true A).mp yes
    obtain ⟨v,hv,neg⟩ := (strict_lift f false A).mp no
    let g := f (Fin.last n)
    change 0 < g u at pos
    change g v < 0 at neg
    let z := (-g v) • u + g u • v
    have hz : z ∈ hyperplane f := by change g ((-g v) • u + g u • v)=0; simp [mul_comm]
    exact strict_iff.mpr ⟨⟨z,hz⟩,positive_combination hu hv (neg_pos.mpr neg) pos⟩
  · intro h
    obtain ⟨v,hv⟩ := strict_iff.mp h
    exact both_of_boundary hn (v:=v.val) hv v.property

/-- A deleted labeling has two extensions exactly if its old open cone
meets the new hyperplane. Counting extensions therefore adds the number
of labelings of the restricted arrangement. -/
theorem card_strictSeparations_succ (f : Fin (n+1) → Module.Dual ℝ E) (hn : f (Fin.last n) ≠ 0) :
    (strictSeparations f).card = (strictSeparations (initial f)).card + (strictSeparations (restrict f)).card := by
  classical
  let P (b : Bool) := Finset.univ.filter (fun A : Finset (Fin n) => StrictSeparation f (lift b A))
  have mem (b) (A : Finset (Fin n)) : A ∈ P b ↔ StrictSeparation f (lift b A) := by simp [P]
  have full : strictSeparations f = (P true).image (lift true) ∪ (P false).image (lift false) := by
    ext B
    rw [mem_strictSeparations, Finset.mem_union]
    constructor
    · intro h
      obtain ⟨b,A,rfl⟩ := lift_cases B
      cases b
      · exact Or.inr (Finset.mem_image.mpr ⟨A,(mem _ _).mpr h,rfl⟩)
      · exact Or.inl (Finset.mem_image.mpr ⟨A,(mem _ _).mpr h,rfl⟩)
    · rintro (h | h)
      all_goals obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp h; exact (mem _ _).mp hA
  have disj : Disjoint ((P true).image (lift true)) ((P false).image (lift false)) := by
    apply Finset.disjoint_left.mpr
    rintro _ hy hn
    obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨B,_,h⟩ := Finset.mem_image.mp hn
    have last : Fin.last n ∈ lift false B := h ▸ (mem_lift_last true A).mpr rfl
    simp at last
  have union : P true ∪ P false = strictSeparations (initial f) := by
    ext A
    simpa only [Finset.mem_union, mem, mem_strictSeparations] using either_iff f A hn
  have inter : P true ∩ P false = strictSeparations (restrict f) := by
    ext A
    simpa only [Finset.mem_inter, mem, mem_strictSeparations] using both_iff f A hn
  rw [full,Finset.card_union_of_disjoint disj,Finset.card_image_of_injective _ (lift_injective true),
    Finset.card_image_of_injective _ (lift_injective false),← Finset.card_union_add_card_inter,union,inter]

end Youden.Cover
