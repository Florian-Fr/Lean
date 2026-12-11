module

public import TopologicalFLM.ClosureProgram

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms
open TopComb

open Table
variable {F C : Type} [Field F]

variable {A : Table F} {o : Ops F C} {D r : ℕ}

def vectors (v : ∀ d,C → A.M d) (d) (s : List C) : Set (A.M d) := {y | ∃ x ∈ s, v d x = y}
def sp (v : ∀ d,C → A.M d) (d) (s : List C) := Submodule.span F (vectors v d s)
def independent (v : ∀ d,C → A.M d) (d) (s : List C) := LinearIndependent F (fun i : Fin s.length => v d (s.get i))
/-- Specifications of the existing expanded-complex and linear algebra routines.
No condition on the generated algebra or any of its powers occurs here. -/
structure Reads (A : Table F) (o : Ops F C) (D : ℕ) where
  v : ∀ d,C → A.M d
  unit : v 0 o.one = A.one
  atoms : ∀ d,d ≤ D → sp v d (o.atoms d) = ⊤
  multiply : ∀ d a b,a+b=d → d ≤ D → ∀ x y,v d (o.times a b x y) = A.mul d a b (v a x) (v b y)
  preserve : ∀ d,d ≤ D → ∀ s, sp v d (o.thin d s) = sp v d s
  free : ∀ d,d ≤ D → ∀ s, independent v d (o.thin d s)
  solve : ∀ d,d ≤ D → ∀ s z,v d z ∈ sp v d s →
    ∑ i : Fin s.length, o.solve d s z i • v d (s.get i) = v d z

namespace Reads
variable (w : Reads A o D)
theorem mem (d) (s : List C) (x : C) (h : x ∈ s) : w.v d x ∈ sp w.v d s :=
  Submodule.subset_span ⟨x,h,rfl⟩
theorem mono (d) {s t : List C} (h : ∀ x,x ∈ s → x ∈ t) : sp w.v d s ≤ sp w.v d t :=
  Submodule.span_mono (by rintro _ ⟨x,hx,rfl⟩;exact ⟨x,h _ hx,rfl⟩)

def stage (r n k d) := sp w.v d (get (o.rounds r D n) k d)
theorem stage_step (r n k d) (hk : k ≤ D) (hd : d ≤ D) :
    w.stage r (n+1) k d = sp w.v d (o.pool r (o.rounds r D n) k d) := by
  unfold stage
  rw [Ops.rounds,get_tabulate _ hk hd,w.preserve d hd]
theorem sound (n k d : ℕ) (hk : 1 ≤ k) (hb : k ≤ D) (hd : d ≤ D) :
    w.stage r n k d ≤ A.space r k d := by
  induction n generalizing k d with
  | zero =>
    unfold stage
    rw [Ops.rounds,get_tabulate _ hb hd]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,_⟩
    simp at hx
  | succ n ih =>
    rw [w.stage_step r n k d hb hd]
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    rcases (o.pool_spec _ _ _ _ _).mp hz with hs|⟨a,b,_,ha,hb',e,x,hx,y,hy,rfl⟩
    · unfold Ops.seed at hs
      split_ifs at hs with h₁ h₂ h₃
      · simp at hs
      · have h : k=1 := by omega
        subst k;subst d
        simp only [List.mem_singleton] at hs
        rw [hs,w.unit];exact .unit
      · have h : k=1 := by omega
        subst k;exact .low ⟨by omega,h₃⟩ _
      · simp at hs
    rw [w.multiply d a b e hd]
    have hp : previous k ≤ D := by unfold previous;omega
    exact Part.mul hk ⟨ha,hb',e⟩
      (ih _ _ (le_max_left ..) hp (by omega) (w.mem _ _ x hx))
      (ih 1 b le_rfl (by omega) (by omega) (w.mem _ _ y hy))

theorem complete {k d : ℕ} {z : A.M d} (hz : A.Part r k d z) (n : ℕ) (hn : d < n) (hk : k ≤ D) (hd : d ≤ D) :
    z ∈ w.stage r n k d := by
  induction hz generalizing n with
  | unit =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [w.stage_step _ _ _ _ hk hd,←w.unit]
    apply w.mem; simp [Ops.pool,Ops.seed]
  | @low d h x =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [w.stage_step _ _ _ _ hk hd]
    refine w.mono d (s := o.atoms d) ?_ ?_
    · intro x hx;exact (o.pool_spec _ _ _ _ _).mpr (.inl (by simpa [Ops.seed,h.1.ne',h.2] using hx))
    rw [w.atoms d hd];trivial
  | zero => exact Submodule.zero_mem _
  | add _ _ i j => exact Submodule.add_mem _ (i _ hn hk hd) (j _ hn hk hd)
  | smul t _ i => exact Submodule.smul_mem _ _ (i _ hn hk hd)
  | @mul k d a b x y hk' he _ _ i j =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hi := i n (by omega) (by unfold previous;omega) (by omega)
    have hj := j n (by omega) (by omega) (by omega)
    rw [w.stage_step _ _ _ _ hk hd]
    refine LinearMap.BilinMap.apply_apply_mem_of_mem_span _ _ _ _ ?_ x y hi hj
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    rw [←w.multiply _ _ _ he.2.2 hd]
    apply w.mem
    exact (o.pool_spec _ _ _ _ _).mpr (.inr ⟨a,b,hk',he.1,he.2.1,he.2.2,u,hu,v,hv,rfl⟩)

theorem basis (k d) (hk : 1 ≤ k) (hb : k ≤ D) (hd : d ≤ D) :
    sp w.v d (get (o.answer r D) k d) = A.space r k d ∧ independent w.v d (get (o.answer r D) k d) := by
  refine ⟨le_antisymm (w.sound _ k d hk hb hd) (fun _ h => w.complete h _ (by omega) hb hd),?_⟩
  rw [Ops.answer,Ops.rounds,get_tabulate _ hb hd]
  exact w.free d hd _
end Reads
end TopologicalFLM.Algorithms
