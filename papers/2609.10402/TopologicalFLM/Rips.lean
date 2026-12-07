module

public import TopologicalFLM.Angular
public import TopologicalFLM.FlagComplex

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM

namespace Rips
open Examples
variable {d : ℕ} {V : Type*}
structure Model (d : ℕ) (V : Type*) where
  v : V → S d
  s : Equiv.Perm V
  ss : Function.Involutive s
  equiv : ∀ i, v (s i) = -v i

def whole (d : ℕ) : Model d (S d) := ⟨id,Equiv.neg _,neg_neg,fun _ => rfl⟩
def sample (T : Finset (S d)) (h : ∀ x ∈ T, -x ∈ T) : Model d T := by
  let s : ↥T → ↥T := fun i => ⟨-i.val,h _ i.property⟩
  have hi : Function.Involutive s := fun _ => Subtype.ext (neg_neg _)
  exact ⟨Subtype.val,⟨s,s,hi,hi⟩,hi,fun _ => rfl⟩

variable (M : Model d V) {r : ℝ}
def graph (hr : r < Real.pi) : Flag.Data V where
  R i j := θ (M.v i) (M.v j) ≤ r
  s := M.s
  ss := M.ss
  symm i j h := by rw [comm]; exact h
  swap i j := by rw [M.equiv,M.equiv,neg_left,neg_right]
  noPair i := by rw [M.equiv,neg_right,self,sub_zero]; exact hr.not_ge

theorem refl (hr : r < Real.pi) (h : 0 ≤ r) : Flag.Refl (graph M hr) := fun i => by simpa [graph]
/-- The geometric realization uses the final topology of all closed simplices. -/
def vr (hr : r < Real.pi) (h : 0 ≤ r) := Flag.complex (graph M hr) (refl M hr h)
def action (hr : r < Real.pi) (h : 0 ≤ r) := Flag.action (refl M hr h)

theorem rank_le (hr : r < Real.pi) : Flag.RankLE (graph M hr) (packing d (Real.pi-r)) := by
  classical
  intro C hC
  let p := fun i => projection d (M.v i)
  have sep (i) (hi : i ∈ C) (j) (hj : j ∈ C) (hn : i ≠ j) :
      Real.pi-r ≤ pdist (p i) (p j) := by
    obtain ⟨a,b⟩ := hC i hi j hj hn
    change θ (M.v i) (M.v j) ≤ r at a
    change θ (M.v i) (M.v (M.s j)) ≤ r at b
    rw [M.equiv,neg_right] at b
    rw [pdist_proj,Rips.sep,neg_right]
    exact le_min (by linarith) (by linarith)
  have inj : Set.InjOn p (↑C : Set V) := by
    intro i hi j hj he
    by_contra hn
    have hh := sep i hi j hj hn
    rw [he] at hh
    linarith [pdist_self (p j)]
  have h : Packed (Real.pi-r) (C.image p) := by
    intro i hi j hj hn
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
    exact sep a ha b hb (fun e => hn (congrArg p e))
  exact le_csSup (packed_bdd d (sub_pos.mpr hr)) ⟨_,h,Finset.card_image_iff.mpr inj⟩

theorem finite_bound [Fintype V] [Nontrivial V] (hr : r < Real.pi) (h : 0 ≤ r) :
    index (action M hr h) ≤ ↑(4*(packing d (Real.pi-r) : ℝ)*Real.log (Fintype.card V)^2 : ℝ) :=
  Flag.map_bound (refl M hr h) (refl M hr h) id (fun _ _ h => h) (fun _ => rfl)
    (packing_pos d (sub_pos.mpr hr)) (rank_le M hr)

/-- Corollary 37 (48). The card of the sample is the number of signed vertices. -/
theorem antipodal_sample (T : Finset (S d)) (hT : ∀ x ∈ T, -x ∈ T) (hn : T.Nonempty)
    (hr : r < Real.pi) (h : 0 ≤ r) :
    index (action (sample T hT) hr h) ≤ ↑(4*(packing d (Real.pi-r) : ℝ)*Real.log T.card^2 : ℝ) := by
  obtain ⟨x,hx⟩ := hn
  have : Nontrivial ↥T := ⟨⟨-x,hT _ hx⟩,⟨x,hx⟩,fun e =>
    (projectiveDoubleCover d).free x (congrArg Subtype.val e)⟩
  simpa using finite_bound (sample T hT) hr h

def lifted (T : Finset (RP d)) : Model d (Signed.Label ↥T) where
  v := Sum.elim (fun i => rep i.val) (fun i => -rep i.val)
  s := Signed.flip _
  ss := Signed.twice
  equiv := by rintro (i|i) <;> simp

theorem net {ε : ℝ} (T : Finset (RP d)) (h : Covers ε T) (he : 2*ε < Real.pi) :
    ∃ f : S d → Signed.Label ↥T, (∀ x, θ x ((lifted T).v (f x)) < ε) ∧
      (∀ x, f (-x) = Signed.flip _ (f x)) := by
  classical
  choose ν hν hp using h
  let q := fun x : S d => (⟨ν (projection d x),hν _⟩ : ↥T)
  let y := fun x => rep (q x).val
  have eq (x : S d) : q (-x) = q x := by
    apply Subtype.ext
    exact congrArg ν ((projectiveDoubleCover d).deck x)
  have yy (x : S d) : y (-x) = y x := congrArg (fun t : ↥T => rep t.val) (eq x)
  have near (x : S d) : θ x (y x) < ε ∨ θ x (-(y x)) < ε := by
    have hh := hp (projection d x)
    rw [← rep_proj (ν _),pdist_proj] at hh
    exact min_lt_iff.mp hh
  let f : S d → Signed.Label ↥T := fun x => if θ x (y x) < ε then .inl (q x) else .inr (q x)
  refine ⟨f,fun x => ?_,fun x => ?_⟩
  · unfold f
    split_ifs with hh
    · exact hh
    · exact (near x).resolve_left hh
  · have hn : θ (-x) (y (-x)) < ε ↔ ¬ θ x (y x) < ε := by
      rw [yy,neg_left]
      constructor
      · intro hh h'; linarith
      · intro h'; simpa only [neg_right] using (near x).resolve_left h'
    unfold f
    by_cases h' : θ x (y x) < ε <;> simp [hn,h',eq]

/-- Corollary 37 (49), including the infinite vertex set. -/
theorem whole_sphere (d : ℕ) {r ε : ℝ} (hr : r < Real.pi) (h : 0 ≤ r)
    (he : 0 < ε) (hε : 2*ε < Real.pi-r) :
    index (action (whole d) hr h) ≤
      ↑(4*(packing d (Real.pi-r-2*ε) : ℝ)*Real.log (2*(covering d ε : ℝ))^2 : ℝ) := by
  obtain ⟨T,hT,hcard⟩ := covering_attained d he
  obtain ⟨x⟩ := sphere_nonempty d
  obtain ⟨j,hj,_⟩ := hT (projection d x)
  have : Nonempty ↥T := ⟨⟨j,hj⟩⟩
  obtain ⟨f,hf,ho⟩ := net T hT (by linarith)
  have hr' : r+2*ε < Real.pi := by linarith
  have h' : 0 ≤ r+2*ε := by positivity
  let y := fun x => (lifted T).v (f x)
  have edge (a b) (hh : (graph (whole d) hr).R a b) : (graph (lifted T) hr').R (f a) (f b) := by
    change θ a b ≤ r at hh
    change θ (y a) (y b) ≤ r+2*ε
    have ha : θ a (y a) < ε := hf a
    have hb : θ b (y b) < ε := hf b
    rw [comm] at ha
    linarith [triangle (y a) a (y b),triangle a b (y b)]
  have H := Flag.map_bound (refl (whole d) hr h) (refl (lifted T) hr' h') f edge ho
    (packing_pos d (sub_pos.mpr hr')) (rank_le (lifted T) hr')
  rw [show Real.pi-(r+2*ε) = Real.pi-r-2*ε by ring] at H
  simpa [action,Fintype.card_sum,← hcard,two_mul] using H
end Rips

end TopologicalFLM
