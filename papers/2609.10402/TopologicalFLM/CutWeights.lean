module

public import TopologicalFLM.FlagRisk
public import TopologicalFLM.CoverBound

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Neighborhood
open TopComb
open AbstractSimplicialComplex TauCeti.SetLike Topology
open scoped Classical
variable {I V : Type*} [Fintype V] (K : AbstractSimplicialComplex V)

variable {X : Type*} [TopologicalSpace X]
/-- A nonempty upper level set of the positive coordinates. -/
def Cut (w : I → ℝ) (s : Finset I) := s.Nonempty ∧ ∀ i ∈ s, 0 < w i ∧ ∀ j ∉ s, w j < w i

theorem risk_good (a : Finset I → V) {p : V → ℝ} (hp : p ∈ simplex V) (w : I → ℝ) (z : Finset V)
    (n m : ℕ) (s : Finset I) (hs : s.card = m) (t : Finset V) (hl : risk K a p m s n t < 1)
    (hz : ∀ v ∈ z, v ∈ t ∨ ∃ u ⊆ s, Cut w u ∧ a u = v) : Good K z := by
  induction m generalizing s t with
  | zero =>
    have h : Good K t := by
      by_contra h
      simp [risk,failure_one K hp n h] at hl
    refine h.sub (fun v hv => ?_)
    rcases hz v hv with h | ⟨u,hu,⟨hn,_⟩,_⟩
    · exact h
    have := card_le_card hu; have := hn.card_pos; omega
  | succ m ih =>
    obtain ⟨i,hi,hm⟩ := exists_min_image s w (card_pos.mp (by omega))
    have hh := single_le_sum (f := fun j => risk K a p m (s.erase j) n (insert (a s) t))
      (fun j _ => risk_nonneg K a p hp.1 ..) hi
    apply ih (s.erase i) (by rw [card_erase_of_mem hi,hs];omega) (insert (a s) t) (hh.trans_lt hl)
    intro v hv
    rcases hz v hv with h|⟨u,hu,hc,he⟩
    · exact .inl (mem_insert_of_mem h)
    by_cases hiu : i ∈ u
    · have eq : s = u := Subset.antisymm (fun j hj => by
        by_contra h; exact (hm j hj).not_gt ((hc.2 i hiu).2 _ h)) hu
      exact .inl (by rw [eq,he];exact mem_insert_self ..)
    exact .inr ⟨u,fun j hj => mem_erase.mpr ⟨fun e => hiu (e ▸ hj),hu hj⟩,hc,he⟩

variable [Fintype I]
theorem Cut.sub {w : I → ℝ} {s : Finset I} (h : Cut w s) : s ⊆ supp w :=
  fun i hi => mem_supp.mpr (h.2 i hi).1.ne'
theorem Cut.cover (w : I → ℝ) (hw : w ∈ simplex I) : Cut w (supp w) := by
  refine ⟨supp_nonempty hw,fun i hi => ?_⟩
  have h := (hw.1 i).lt_of_ne' (mem_supp.mp hi)
  exact ⟨h, fun j hj => by rw [not_not.mp (mt mem_supp.mpr hj)]; exact h⟩

theorem Cut.isOpen (s : Finset I) : IsOpen {w : I → ℝ | Cut w s} := by
  by_cases h : s.Nonempty
  swap
  · simp [Cut,h]
  simp only [Cut,h,true_and,Set.ofPred_forall,Set.ofPred_and]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ => ?_
  exact (isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply j) (continuous_apply i))

theorem partition [NormalSpace X] (U : I → Set X) (ho : ∀ i,IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ w : C(X,I → ℝ), (∀ x, w x ∈ simplex I) ∧ ∀ x i, i ∈ supp (w x) → x ∈ U i := by
  obtain ⟨f,hf⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    (s := Set.univ) isClosed_univ U ho (locallyFinite_of_finite _)
    (fun x _ => Set.mem_iUnion.mpr (hc x))
  let w : C(X,I → ℝ) := ⟨fun x i => f i x,by fun_prop⟩
  refine ⟨w,fun x => ⟨fun i => f.nonneg i x,?_⟩,fun x i h => hf i (subset_closure (show w x i ≠ 0 from mem_supp.mp h))⟩
  change ∑ i,f i x = 1
  simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one (Set.mem_univ x)

theorem cut_weights (a : Finset I → V) :
    ∃ b : C(simplex I,V → ℝ), (∀ x, b x ∈ simplex V) ∧ ∀ x v, v ∈ supp (b x) → ∃ u, Cut x.val u ∧ a u = v := by
  let U := fun v => ⋃ (s : Finset I) (_ : a s = v),{x : simplex I | Cut x.val s}
  have ho (v) : IsOpen (U v) := isOpen_iUnion (fun s => isOpen_iUnion (fun _ => (Cut.isOpen s).preimage continuous_subtype_val))
  have hc (x : simplex I) : ∃ v, x ∈ U v := ⟨a (supp x.val),Set.mem_iUnion₂.mpr ⟨supp x.val,rfl,Cut.cover _ x.2⟩⟩
  obtain ⟨b,hb,hs⟩ := partition U ho hc
  refine ⟨b,hb,fun x v hv => ?_⟩
  obtain ⟨u,hu,h⟩ := Set.mem_iUnion₂.mp (hs x v hv)
  exact ⟨u,h,hu⟩

variable {K} {k : ℕ} (D : Boxes K k I)
/-- The assignment lands in the given complex on the low skeleton.
On a live simplex every output label is supported by each witness. -/
theorem Boxes.map [Nonempty V] :
    ∃ b : C(simplex I,V → ℝ), (∀ x, b x ∈ simplex V) ∧
      (∀ x p, p ∈ simplex V → D.In (supp x.val) p → supp (b x) ⊆ supp p) ∧
      (∀ x, D.Live (supp x.val) → (supp x.val).card ≤ k → Good K (supp (b x))) := by
  obtain ⟨a,ha⟩ := D.labels
  obtain ⟨b,hb,hc⟩ := cut_weights a
  refine ⟨b,hb,fun x p hp hd v hv => ?_,fun x hl hk => ?_⟩
  · obtain ⟨u,hu,rfl⟩ := hc x v hv
    have he := D.sub hd hu.sub
    exact mem_supp.mpr ((ha _ hu.1 ⟨p,hp,he⟩).1 _ he).ne'
  obtain ⟨p,hp,hh⟩ := hl
  have hr := (ha _ (supp_nonempty x.property) ⟨p,hp,hh⟩).2 hk p hp.1 (fun i hi => (hh i hi).2)
  refine risk_good K a hp x.val _ _ _ _ rfl ∅ (hr.trans_le ((div_le_one (cost_pos k)).mpr (cost_mono hk))) ?_
  intro v hv
  obtain ⟨u,hu,he⟩ := hc x v hv
  exact .inr ⟨u,hu.sub,hu,he⟩
end TopologicalFLM.Neighborhood
