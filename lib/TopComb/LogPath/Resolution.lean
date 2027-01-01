module

public import TopComb.LogPath.Total

/-!
# Correctness of the log-path algorithm

Theorem 7 of arXiv:2512.08652v2. Successive lifts through the augmentation,
edge incidence and triangle incidence solve the mapping cone equations.
-/

@[expose] public section

noncomputable section

open TopComb.PathResolution

namespace TopComb.LogPath

variable {I : Type} {B : Bifiltration I} (P : B.Selection)

/-- Simultaneously lift a chain and a prescribed cycle over its boundary. -/
theorem lifts : (augmentation P).LiftsCycles := by
  rintro i s x ⟨g,r,t⟩ hx hy he hz
  change B.chains.d x = B.shape.aug g at he
  change delta P (g,r,t) = 0 at hz
  rw [delta_apply] at hz
  have h₁ : P.zeroth g + p₁ B.shape r = 0 := congrArg Prod.fst hz
  have h₂ : correct P g + first P r + p₂ B.shape t = 0 :=
    congrArg (fun z => z.2.1) hz
  obtain ⟨a,ha,hα⟩ := (B.shape.exact_row (i+1) s).2.2 x hx
  have hag : P.zeroth a + g ∈ B.shape.generators i s :=
    Submodule.add_mem _ (by simpa using P.zeroth_mem ha) hy.1
  have hker : B.shape.aug (P.zeroth a + g) = 0 := by
    rw [map_add,P.aug_zeroth,hα,he,twice]
  let b := routes B.shape s (P.zeroth a + g)
  have hb : b ∈ edges B.shape i s := routes_mem _ hag
  have hbg : P.zeroth a + p₁ B.shape b = g := by
    rw [show p₁ B.shape b = _ from p₁_routes _ s hker,twice_left]
  let w := correct P a + first P b + r
  have hw : w ∈ edges B.shape (i-1) s :=
    Submodule.add_mem _ (Submodule.add_mem _ (by simpa using correct_mem P ha)
      (first_mem P hb)) hy.2.1
  have hw' : p₁ B.shape w = 0 := by
    unfold w
    rw [map_add,map_add,p₁_correct,p₁_first,← map_add,hbg,h₁]
  obtain ⟨hp,hf,_⟩ := fill_spec hw hw'
  have hbr : correct P a + first P b + p₂ B.shape (fill w) = r := by
    rw [hp]
    exact twice_left _ _
  refine ⟨(a,b,fill w),⟨ha,?_,?_⟩,hα,?_⟩
  · simpa using hb
  · simpa using hf
  · change delta P (a,b,fill w) = (g,r,t)
    rw [delta_apply,hbg,hbr]
    refine Prod.ext rfl (Prod.ext rfl (p₂_injective _ ?_))
    change p₂ B.shape (lower P a b (fill w)) = p₂ B.shape t
    rw [p₂_lower,hbg,hbr]
    exact add_right_cancel (h₂.trans (twice (p₂ B.shape t)).symm)

/-- **Theorem 7.** The total complex of diagram (13) is a free resolution
for every allowed choice of the facet copies. -/
theorem free_resolution : (augmentation P).IsFreeResolution where
  free i := ⟨(frame P i).Label,(frame P i).birth,⟨Frame.decomposition (F := total P)
    (i := i) (frame P i)⟩⟩
  quasiIso := (augmentation P).isIso_onHomology (lifts P)

/-- The log-path construction using binary search for the facet copies. -/
theorem log_path_resolution (B : Bifiltration I) :
    (augmentation (selection B)).IsFreeResolution :=
  free_resolution _

end TopComb.LogPath
