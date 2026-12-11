module

public import TopologicalFLM.ExchangeComplex

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Exchange
open Examples NormedSpace

/-- Two continuous surjections from one compact space with the same fibers. -/
theorem same_fibers {D X Y : Type*} [TopologicalSpace D] [CompactSpace D]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    (f : D → X) (g : D → Y) (hf : Continuous f) (hg : Continuous g)
    (sf : Function.Surjective f) (sg : Function.Surjective g)
    (he : ∀ x y, f x = f y ↔ g x = g y) : Nonempty (X ≃ₜ Y) := by
  let H : Set (X × Y) := range (fun d => (f d,g d))
  have : CompactSpace H := isCompact_iff_compactSpace.mp (isCompact_range (hf.prodMk hg))
  let l := fun p : H => p.val.1
  let r := fun p : H => p.val.2
  have el : Function.Bijective l := by
    refine ⟨?_,fun x => ?_⟩
    · rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩ e
      exact Subtype.ext (Prod.ext e ((he _ _).mp e))
    obtain ⟨a,rfl⟩ := sf x; exact ⟨⟨_,a,rfl⟩,rfl⟩
  have er : Function.Bijective r := by
    refine ⟨?_,fun x => ?_⟩
    · rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩ e
      exact Subtype.ext (Prod.ext ((he _ _).mpr e) e)
    obtain ⟨a,rfl⟩ := sg x; exact ⟨⟨_,a,rfl⟩,rfl⟩
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective l el) (continuous_fst.comp continuous_subtype_val)
  let e' := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective r er) (continuous_snd.comp continuous_subtype_val)
  exact ⟨e.symm.trans e'⟩

namespace Family
variable {d : ℕ} (F : Family (Fin (d+1)))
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
  have ev : r • w.val = s • z.val :=
    F.output_inj (w.property.1.scale F r hr.le) (z.property.1.scale F s hs.le) (by simp [eq])
  have es : r = s := by simpa [w.property.2,z.property.2] using congrArg F.mass ev
  rw [← es] at ev
  exact Subtype.ext (smul_right_injective _ hr.ne' ev)

theorem ray_onto : Function.Surjective F.ray := by
  intro x
  obtain ⟨w,h,he⟩ := F.onto (WithLp.ofLp x.val)
  have norm : ‖x.val‖ = 1 := by simp
  have hw : F.output w ≠ 0 := by
    intro hz
    have : x.val = 0 := congrArg (WithLp.toLp 2) (he.symm.trans hz)
    simp [this] at norm
  let r := (F.mass w)⁻¹
  have hp := F.mass_pos h hw
  have hr : 0 < r := inv_pos.mpr hp
  have full : F.Full (r • w) := ⟨h.scale F r hr.le,by simp [r,hp.ne']⟩
  refine ⟨⟨_,full⟩,Subtype.ext ?_⟩
  change normalize (WithLp.toLp 2 (F.output (r • w))) = x.val
  rw [output_scale,he]
  exact (normalize_smul_of_pos hr x.val).trans (normalize_eq_self_of_norm_eq_one norm)

/-- Lemma 17. The vertex type contains exactly the nonempty members. -/
theorem triangulation : Nonempty (F.complex.Realization ≃ₜ RP d) := by
  apply same_fibers F.bary (fun x => projection d (F.ray x)) F.bary_cont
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

end Family
end Exchange

end TopologicalFLM
