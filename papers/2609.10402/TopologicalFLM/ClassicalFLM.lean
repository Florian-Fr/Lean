module

public import TopologicalFLM.Isometric

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Ball
open Module Signed
variable {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype J] (u : J → X)
theorem max_neg (f : Facet u) : ∃ g : Facet u, g.val = -f.val := by
  have step (v w : Dual ℝ X) (h : active u v ⊆ active u w) : active u (-v) ⊆ active u (-w) := by
    intro i hi
    have hv : flip J i ∈ active u v := by simpa only [mem_active,signed_flip,map_neg,LinearMap.neg_apply] using hi
    simpa only [mem_active,signed_flip,map_neg,LinearMap.neg_apply] using h hv
  refine ⟨⟨-f.val,good_neg u f.property.1,fun g hg h => ?_⟩,rfl⟩
  have hs := f.property.2 (-g) (good_neg u hg) (by simpa using step _ _ h)
  simpa using step _ _ hs

def supports := range (fun f : Facet u => active u f.val)
abbrev Rows := ↥(supports u)
def rowOf (f : Facet u) : Rows u := ⟨_,mem_range_self f⟩
def opposite (a : Rows u) : Rows u := rowOf u (max_neg u a.property.choose).choose

theorem opp (a : Rows u) (i : Label J) : i ∈ (opposite u a).val ↔ flip J i ∈ a.val := by
  have e : active u (a.property.choose : Facet u).val = a.val := a.property.choose_spec
  have hh : flip J i ∈ active u (a.property.choose : Facet u).val ↔ flip J i ∈ a.val := by rw [e]
  rw [← hh,mem_active,signed_flip,map_neg]
  change i ∈ active u _ ↔ _
  rw [mem_active,(max_neg u a.property.choose).choose_spec]
  rfl

theorem inv : Function.Involutive (opposite u) := by
  intro a; apply Subtype.ext; ext i; simp only [opp,twice]

theorem no_flip (a : Rows u) (i : Label J) (hi : i ∈ a.val) : flip J i ∉ a.val := by
  obtain ⟨f,hf⟩ := a.property
  rw [← hf] at hi ⊢
  rw [mem_active] at hi ⊢
  rw [signed_flip,map_neg,hi]; norm_num

attribute [local instance] Classical.propDecidable
def B : PairedMatrix (Rows u) (Label J) where
  B a i := (if i ∈ a.val then 1 else 0) - (if flip J i ∈ a.val then 1 else 0)
  r := (inv u).toPerm _
  s := flip J
  rr := inv u
  ss := twice
  neg_row a i := by
    change (if i ∈ (opposite u a).val then _ else _) - (if flip J i ∈ (opposite u a).val then _ else _) = _
    simp only [opp,twice,neg_sub]
  neg_col _ _ := by simp only [twice,neg_sub]
  bound _ _ := by split_ifs <;> norm_num

variable [Nonempty J] [FiniteDimensional ℝ X]
/-- Remark 3 in the unit-ball model. The second count is the number of distinct facets. -/
theorem classical_flm (h : PolyBall u) {d : ℕ} (hd : finrank ℝ X = d+1) :
    (d : ℝ) ≤ 4*Real.log (2*(Fintype.card J : ℝ))*Real.log (supports u).ncard := by
  classical
  let _ := Fintype.ofFinite (Rows u)
  obtain ⟨x⟩ := sphere_nonempty d
  obtain ⟨f,hf⟩ := coindex u h hd
  let P := Sign.points (incidence u)
  have good (p : P) : ∃ a : Rows u, ∀ i, p.val i ≠ 0 → i ∈ a.val := by
    obtain ⟨a,ha⟩ := p.property.2
    rcases a with a|a
    · exact ⟨rowOf u a,fun i hi => (hit u a i).mp (ha i hi)⟩
    exact ⟨opposite u (rowOf u a),fun i hi => (opp u _ _).mpr ((hit u a _).mp
      ((Sign.hit_flip _ (.inr a) i).mpr (ha i hi)))⟩
  obtain ⟨a,ha⟩ := good (f x)
  obtain ⟨i,hi⟩ : ∃ i, (f x).val i ≠ 0 := by
    by_contra! hn
    simpa [hn] using (f x).property.1.2
  have : Nontrivial (Rows u) := ⟨a,opposite u a,fun e =>
    no_flip u a i (ha _ hi) ((opp u a i).mp (by rw [← e]; exact ha i hi))⟩
  have mem (p : P) : p.val ∈ (B u).region 1 := by
    obtain ⟨a,ha⟩ := good p
    refine ⟨p.property.1,a,p.property.1.2.ge.trans_eq ?_⟩
    apply Finset.sum_congr rfl
    intro j _
    by_cases hn : p.val j = 0
    · simp [hn]
    simp only [B,ha j hn,no_flip u a j (ha j hn),ite_true,ite_false,sub_zero,one_mul]
  let g : C(P,(B u).region 1) := ⟨fun p => ⟨p.val,mem p⟩,continuous_subtype_val.subtype_mk _⟩
  have he := (simplexEstimate inferInstance inferInstance (B u) 1 zero_lt_one le_rfl).pullback
    (τ := Sign.neg (incidence u)) g (fun _ => Subtype.ext rfl)
  have hb := sphere_obstruction (he.pullback (τ := Examples.antipode d) f hf)
  refine (Nat.cast_le.mpr hb).trans ?_
  unfold targetDim
  refine (Nat.floor_le (by positivity)).trans_eq ?_
  rw [Fintype.card_sum,← two_mul,← Nat.card_eq_fintype_card (α := Rows u),Nat.card_coe_set_eq,
    Nat.cast_mul,Nat.cast_ofNat,one_pow,div_one]
end Ball

end TopologicalFLM
