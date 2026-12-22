module

public import TopComb.OddMaps.RipsUpper
public import TopComb.Index.Sphere

@[expose] public section

/-!
# The barycentric zero set in Remark 5.7

The three coordinates of the barycenter on the Vietoris–Rips realization give an odd
map to Euclidean three-space. To exclude an odd map from the seven-sphere, it suffices
to find four continuous odd coordinates without a common zero on the zero set of the
barycenter. Pull back to the seven-sphere and extend by Tietze. Borsuk–Ulam forces an
antipodal coincidence, where the first three coordinates vanish and hence the other
four coordinates would also have to vanish.
-/

noncomputable section

namespace GHSpheres.Katz

open TopComb TopComb.Examples TopComb.Rips

variable {r : ℝ} (hr : r < Real.pi) (h0 : 0 ≤ r)

/-- The affine extension of the inclusion of the unit sphere in three-space. -/
def bary : C((vr (whole 2) hr h0).Realization, EuclideanSpace ℝ (Fin 3)) :=
  OddMaps.affineExtension _ Subtype.val

theorem bary_odd (x : (vr (whole 2) hr h0).Realization) :
    bary hr h0 (action (whole 2) hr h0 x) = -bary hr h0 x :=
  OddMaps.affineExtension_odd (Rips.refl (whole 2) hr h0) Subtype.val (fun _ => rfl) x

/-- The configurations with center of mass at the origin. -/
def fiber : Set (vr (whole 2) hr h0).Realization := {x | bary hr h0 x = 0}

/-- The antipodal action restricted to the barycentric zero set. -/
def flip (x : fiber hr h0) : fiber hr h0 :=
  ⟨action (whole 2) hr h0 x.val, by
    change bary hr h0 (action (whole 2) hr h0 x.val) = 0
    rw [bary_odd, show bary hr h0 x.val = 0 from x.property, neg_zero]⟩

private theorem coincidence (b : C(Sphere 7, EuclideanSpace ℝ (Fin 3)))
    (g : C(Sphere 7, Fin 4 → ℝ)) :
    ∃ x, b x = b (-x) ∧ g x = g (-x) := by
  let F := fun x => Fin.append (b x).ofLp (g x)
  have hc : Continuous F := by
    apply continuous_pi
    intro i
    refine Fin.addCases (m := 3) (n := 4) ?_ ?_ i
    · intro j
      simp only [F, Fin.append_left]
      exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp b.continuous)
    · intro j
      simp only [F, Fin.append_right]
      exact (continuous_apply j).comp g.continuous
  obtain ⟨x, hx⟩ := BorsukUlam.exists_antipodal_eq le_rfl hc
  refine ⟨x, WithLp.ofLp_injective 2 ?_, ?_⟩
  · funext i
    simpa only [F, Fin.append_left] using congrFun hx (Fin.castAdd 4 i)
  · funext i
    simpa only [F, Fin.append_right] using congrFun hx (Fin.natAdd 3 i)

/-- The four-coordinate obstruction on the barycentric zero set for Remark 5.7. -/
theorem no_coindex_of_fiber (g : C(fiber hr h0, Fin 4 → ℝ))
    (hg : ∀ x, g (flip hr h0 x) = -g x) (hne : ∀ x, g x ≠ 0) :
    ¬ CoindexGE (action (whole 2) hr h0) 7 := by
  rintro ⟨f, hf⟩
  let b := (bary hr h0).comp f
  let Z := {x : Sphere 7 | b x = 0}
  have hZ : IsClosed Z := isClosed_eq b.continuous continuous_const
  let u : C(Z, fiber hr h0) :=
    ⟨fun x => ⟨f x.val, x.property⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hZ (g.comp u)
  have hrest (x : Z) : G x.val = g (u x) := DFunLike.congr_fun hG x
  obtain ⟨x, hx, he⟩ := coincidence b G
  have ho : b (-x) = -b x := by
    change bary hr h0 (f (-x)) = -bary hr h0 (f x)
    rw [hf]
    exact bary_odd hr h0 (f x)
  have hz : x ∈ Z := by
    change b x = 0
    ext i
    exact eq_zero_of_neg_eq (congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y i)
      (ho.symm.trans hx.symm))
  have hz' : -x ∈ Z := hx.symm.trans hz
  have ha : u ⟨-x, hz'⟩ = flip hr h0 (u ⟨x, hz⟩) := Subtype.ext (hf x)
  have h : g (u ⟨x, hz⟩) = g (u ⟨-x, hz'⟩) :=
    (hrest ⟨x, hz⟩).symm.trans (he.trans (hrest ⟨-x, hz'⟩))
  rw [ha, hg] at h
  exact hne _ (neg_eq_self.mp h.symm)

end GHSpheres.Katz
