module

public import TopologicalFLM.CutWeights

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Neighborhood
open TopComb
open AbstractSimplicialComplex TauCeti.SetLike Topology
open scoped Classical
variable {I V : Type*} [Fintype V] (K : AbstractSimplicialComplex V)

def epsilon (k : ℕ) : ℝ := 1/(2*cost k)
theorem epsilon_pos (k) : 0 < epsilon k := by unfold epsilon; have := cost_pos k; positivity
def closedLow (k : ℕ) := {p ∈ simplex V | energy K k p ≤ epsilon k}
def low (k : ℕ) := {p ∈ simplex V | energy K k p < epsilon k}

theorem upper {k} (p : closedLow K k) : ∃ q : V → ℝ, (∀ i,p.val i < q i) ∧ energy K k q < 1/cost k := by
  have h : energy K k p.val < 1/cost k :=
    p.2.2.trans_lt (one_div_lt_one_div_of_lt (cost_pos k) (by linarith [cost_pos k]))
  have hc : Continuous (fun t : ℝ => energy K k (fun i => p.val i+t)) :=
    (failure_cont K k ∅).comp (continuous_pi fun _ => continuous_const.add continuous_id)
  have hh : ∀ᶠ t in 𝓝 (0 : ℝ),energy K k (fun i => p.val i+t) < 1/cost k :=
    (isOpen_lt hc continuous_const).mem_nhds (by simpa using h)
  obtain ⟨t,ht,ht'⟩ := (hh.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0)) |>.and self_mem_nhdsWithin).exists
  exact ⟨_,fun i => lt_add_of_pos_right _ ht',ht⟩

theorem cover (k : ℕ) :
    ∃ (s : Finset (closedLow K k)) (D : Boxes K k s) (u : C(closedLow K k,s → ℝ)),
      (∀ i,D.Live {i}) ∧ (∀ p,u p ∈ simplex s) ∧ (∀ p,D.In (supp (u p)) p.val) := by
  have hcomp : IsCompact (closedLow K k) := (compact_simplex V).inter_right (isClosed_le (failure_cont K k ∅) continuous_const)
  have : CompactSpace (closedLow K k) := isCompact_iff_compactSpace.mp hcomp
  choose q hq hq' using upper K (k := k)
  let l := fun (x : closedLow K k) i => x.val i/2
  let U := fun x : closedLow K k => {y : closedLow K k | (∀ i, 0 < x.val i → l x i < y.val i) ∧ ∀ i, y.val i < q x i}
  have ho (x) : IsOpen (U x) := by
    simp only [U,Set.ofPred_and,Set.ofPred_forall]
    refine (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ => ?_).inter (isOpen_iInter_of_finite fun i => ?_)
    · exact isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
    · exact isOpen_lt ((continuous_apply i).comp continuous_subtype_val) continuous_const
  have self (x) : x ∈ U x := ⟨fun i hi => half_lt_self hi,hq x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho (fun x _ => Set.mem_iUnion.mpr ⟨x,self x⟩)
  obtain ⟨u,hu,hu'⟩ := partition (fun x : s => U x) (fun i => ho _) (fun x => by
    obtain ⟨y,hy,hy'⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨⟨y,hy⟩,hy'⟩)
  let D : Boxes K k s :=
    { lo := fun i => l i
      hi := fun i => q i
      nonneg := fun i v => div_nonneg (i.val.property.1.1 v) (by norm_num)
      mass := fun i => by simp [l,←sum_div,i.val.property.1.2]
      small := fun i => hq' _ }
  have hh (i : s) (p) (h : p ∈ U i.val) : D.lo i ≤ p.val ∧ p.val ≤ D.hi i := by
    refine ⟨fun v => ?_,fun v => (h.2 v).le⟩
    by_cases hv : 0 < i.val.val v
    · exact (h.1 v hv).le
    have he := p.property.1.1 v
    change i.val.val v / 2 ≤ p.val v
    linarith
  refine ⟨s,D,u,fun i => ⟨i.val.val,i.val.property.1,?_⟩,hu,fun p i hi => hh i p (hu' p i hi)⟩
  intro j hj; rw [mem_singleton.mp hj]; exact hh i i.val (self _)

def toClosed (k) : C(low K k,closedLow K k) :=
  ⟨fun p => ⟨p.1,p.2.1,p.2.2.le⟩,by fun_prop⟩
def inclusion (k) : C(K.Realization,low K k) :=
  ⟨fun x => ⟨coord K x,coord_prob K x,(energy_coord K _ _).trans_lt (epsilon_pos _)⟩,(coord K).continuous.subtype_mk _⟩
def inclClosed (k) := (toClosed K k).comp (inclusion K k)
end TopologicalFLM.Neighborhood
