module

public import TopologicalFLM.RadialWeights

@[expose] public section
noncomputable section
open Set Topology
namespace TopologicalFLM.Radial
open TopComb

open LP AbstractSimplicialComplex TauCeti.SetLike Examples NormedSpace
namespace Frame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Frame E)
theorem by_anchor {w z : F.Duo} (h : F.OK w) (hh : F.OK z) (he : F.unsigned w = F.unsigned z)
    {a : F.V} (ha : 0 < w.1 a) (ha' : 0 < z.1 a) : w = z := by
  have step (w z : F.Duo) (h : F.OK w) (hh : F.OK z) (he : F.unsigned w = F.unsigned z)
      (ha : 0 < w.1 a) (ha' : 0 < z.1 a) : w.1 ≤ z.1 := by
    obtain ⟨f,hf,h₁,_⟩ := h.2.2.2
    obtain ⟨g,hg,g₁,g₂⟩ := hh.2.2.2
    intro b
    by_contra! hb
    have hwb : 0 < w.1 b := (hh.1 b).trans_lt hb
    have heq : w.1 b + w.2 b = z.1 b + z.2 b := congrFun he b
    have hzb : 0 < z.2 b := by have h' : 0 ≤ w.2 b := h.2.1 b; linarith
    exact F.incompat f g hf hg a b (h₁ a ha) (h₁ b hwb) (g₁ a ha') (g₂ b hzb)
  have eq := le_antisymm (step w z h hh he ha ha') (step z w hh h he.symm ha' ha)
  change w.1 + w.2 = z.1 + z.2 at he
  rw [eq] at he
  exact Prod.ext eq (add_left_cancel he)

theorem unsigned_inj {w z : F.Duo} (h : F.Full w) (h' : F.Full z) (e : F.unsigned w = F.unsigned z) :
    w = z ∨ w = z.swap := by
  have ex : ∃ a, 0 < F.unsigned w a := by
    by_contra! hn
    have hm : F.mass w ≤ 0 := Finset.sum_nonpos fun i _ => hn i
    linarith [h.2]
  obtain ⟨a,ha⟩ := ex
  have one (t : F.Duo) (ht : 0 < F.unsigned t a) : 0 < t.1 a ∨ 0 < t.2 a := by
    change 0 < t.1 a + t.2 a at ht
    by_contra! hh
    linarith [hh.1,hh.2]
  rcases one w ha with hw|hw <;> rcases one z (e ▸ ha) with hz|hz
  · exact Or.inl (F.by_anchor h.1 h'.1 e hw hz)
  · exact Or.inr (F.by_anchor h.1 (h'.1.swap F) (by simp [e]) hw hz)
  · exact Or.inr (F.by_anchor h'.1 (h.1.swap F) (by simp [e]) hz hw |> congrArg Prod.swap |>.symm)
  · exact Or.inl (congrArg Prod.swap (F.by_anchor (h.1.swap F) (h'.1.swap F) (by simp [e]) hw hz))


theorem output_inj {w z : F.Duo} (h : F.Full w) (h' : F.Full z) (he : F.output w = F.output z) : w = z := by
  have dir (w z : F.Duo) (h : F.Full w) (h' : F.Full z) (he : F.output w = F.output z) :
      Asc F.objectives (F.unsigned (w-z)) :=
    h'.1.2.2.1 _ (by simp [h.2,h'.2]) (by simp [he])
      (fun i hi => sub_nonneg.mpr ((le_of_not_gt hi).trans (h.1.1 i)))
      (fun i hi => sub_nonneg.mpr ((le_of_not_gt hi).trans (h.1.2.1 i)))
  have hb := balanced _ (dir w z h h' he) (by rw [← map_neg,neg_sub]; exact dir z w h' h he.symm)
  have hu : F.unsigned w = F.unsigned z := by
    rw [← sub_eq_zero,← map_sub]
    funext i
    exact hb (LinearMap.proj i) (List.mem_map.mpr ⟨i,by simp,rfl⟩)
  rcases F.unsigned_inj h h' hu with e|e
  · exact e
  rw [e,output_swap] at he
  have hz : (2 : ℝ) • F.output z = 0 := by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp he
  exact (h'.nonzero F ((smul_eq_zero.mp hz).resolve_left (by norm_num))).elim

abbrev D := {w : F.Duo // F.Full w}
def back (w : F.D) : F.D := ⟨w.val.swap,w.property.swap F⟩

theorem unsigned_cont : Continuous F.unsigned := F.unsigned.continuous_of_finiteDimensional
theorem mass_cont : Continuous F.mass := F.mass.continuous_of_finiteDimensional
theorem output_cont : Continuous F.output := F.output.continuous_of_finiteDimensional

theorem ok_closed : IsClosed {w | F.OK w} :=
  isClosed_validPairs F.Valid fun h hu hv => h.sub F hu hv

instance : CompactSpace F.D := by
  change CompactSpace ↥({w | F.OK w} ∩ {w : F.Duo | F.cost (w.1 + w.2) = 1})
  exact isCompact_iff_compactSpace.mp
    (isCompact_of_le_cost F.le_cost F.ok_closed fun _ hw => ⟨hw.1,hw.2.1⟩)

def complex : AbstractSimplicialComplex F.V := pairComplex F.Valid F.singleton

def bary (w : F.D) : F.complex.Realization :=
  pairPoint w.val.1 w.val.2 w.property.1.1 w.property.1.2.1 w.property.1.2.2 w.property.2

theorem bary_cont : Continuous F.bary :=
  continuous_pairPoint continuous_subtype_val _ _ _ _

theorem bary_onto : Function.Surjective F.bary := by
  intro x
  obtain ⟨p,q,hp,hq,hv,hm,he⟩ := exists_pairPoint (fun h hu hv => h.sub F hu hv) x
  exact ⟨⟨(p,q),⟨hp,hq,hv⟩,hm⟩,F.complex.injective_realization_coe he⟩

theorem bary_eq (w z : F.D) : F.bary w = F.bary z ↔ w = z ∨ w = F.back z :=
  pairPoint_eq_iff.trans ⟨fun he => (F.unsigned_inj w.property z.property he).imp Subtype.ext
    Subtype.ext, by rintro (rfl|rfl); exacts [rfl, F.unsigned_swap _]⟩


variable {d : ℕ} (F : Frame (Fin (d+1) → ℝ))
def vec (w : F.Duo) := WithLp.toLp 2 (F.output w)
theorem vec_ne (w : F.D) : F.vec w.val ≠ 0 := fun h => w.property.nonzero F (congrArg WithLp.ofLp h)
def ray (w : F.D) : Sphere d :=
  ⟨normalize (F.vec w.val),by simpa using norm_normalize (F.vec_ne w)⟩
theorem ray_cont : Continuous F.ray := by
  have hv : Continuous (fun w : F.D => F.vec w.val) :=
    (show Continuous (WithLp.toLp 2 : (Fin (d+1) → ℝ) → _) by fun_prop).comp (F.output_cont.comp continuous_subtype_val)
  exact ((hv.norm.inv₀ (fun w => norm_ne_zero_iff.mpr (F.vec_ne w))).smul hv).subtype_mk _
theorem ray_swap (w : F.D) : F.ray (F.back w) = -F.ray w := by
  apply Subtype.ext
  change normalize (WithLp.toLp 2 (F.output w.val.swap)) = -normalize (F.vec w.val)
  rw [output_swap]; exact normalize_neg _

theorem ray_inj : Function.Injective F.ray := by
  intro w z e
  let r := ‖F.vec w.val‖⁻¹
  let s := ‖F.vec z.val‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr (F.vec_ne w))
  have hs : 0 < s := inv_pos.mpr (norm_pos_iff.mpr (F.vec_ne z))
  have eq : r • F.output w.val = s • F.output z.val := congrArg (fun x : Sphere d => WithLp.ofLp x.val) e
  have le (w z : F.D) (r s : ℝ) (hs : 0 < s) (eq : r • F.output w.val = s • F.output z.val) : r ≤ s := by
    obtain ⟨f,hf,he⟩ := w.property.active F
    have h := congrArg f eq
    rw [map_smul,map_smul,he,smul_eq_mul,smul_eq_mul,mul_one] at h
    rw [h]
    exact mul_le_of_le_one_right hs.le (F.evaluation (z.property.law F) f hf).1
  rw [← le_antisymm (le w z r s hs eq) (le z w s r hr eq.symm)] at eq
  exact Subtype.ext (F.output_inj w.property z.property (smul_right_injective _ hr.ne' eq))

theorem ray_onto : Function.Surjective F.ray := by
  intro x
  have norm : ‖x.val‖ = 1 := by simp
  obtain ⟨t,ht,hx,f,hf,he⟩ := F.reach (WithLp.ofLp x.val) (by
    intro hz; have : x.val = 0 := congrArg (WithLp.toLp 2) hz
    simp [this] at norm)
  obtain ⟨w,hw,he⟩ := F.solve hx hf he
  refine ⟨⟨w,hw⟩,Subtype.ext ?_⟩
  change normalize (WithLp.toLp 2 (F.output w)) = x.val
  rw [he]
  exact (normalize_smul_of_pos ht x.val).trans (normalize_eq_self_of_norm_eq_one norm)

theorem triangulation : Nonempty (F.complex.Realization ≃ₜ RP d) := by
  apply Exchange.same_fibers F.bary (fun x => projection d (F.ray x)) F.bary_cont
    ((projection d).continuous.comp F.ray_cont) F.bary_onto ((projectiveDoubleCover d).onto.comp F.ray_onto)
  intro w z
  rw [bary_eq]
  constructor
  · rintro (rfl|rfl)
    · rfl
    rw [ray_swap]; exact (projectiveDoubleCover d).deck _
  intro h
  rcases (projectiveDoubleCover d).fiber _ _ h with he|he
  · exact Or.inl (F.ray_inj he)
  exact Or.inr (F.ray_inj (he.trans (F.ray_swap _).symm))


end Frame

/-- Lemma 16. The count in the conclusion uses the actual extreme points of P. -/
theorem polytope_quotient (d : ℕ) (P : Set (Fin (d+1) → ℝ)) (hc : IsCompact P) (hv : Convex ℝ P)
    (hf : (vertices P).Finite) (ho : 0 ∈ interior P) (sym : ∀ x ∈ P, -x ∈ P) (sep : Separated P) :
    ∃ (V : Type) (_ : Fintype V) (K : AbstractSimplicialComplex V),
      Nonempty (K.Realization ≃ₜ RP d) ∧ 2*Fintype.card V = (vertices P).ncard := by
  obtain ⟨F,hF⟩ := frame hc hv hf ho sym sep
  exact ⟨F.V,inferInstance,F.complex,F.triangulation,hF⟩
end TopologicalFLM.Radial
