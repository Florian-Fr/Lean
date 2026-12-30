module

public import TopComb.BorelDiagonal.Gram.Euler

/-!
# Anchored parity for maps of the complete skeleton

Let `a` be a linear map of chains that is a chain map on the faces of a face family `U`
(`ChainMapOn`), preserves dimensions into a target `T` (`GradedMap`), sends disjoint faces of `U` to
chains supported on disjoint faces (`DisjointMapOn`) and sends vertices to odd sums of vertices.
Then periodic diagonal classes and their gradings pull back along `a`
(`TopComb.BorelDiagonal.Gram.pullback_lift`, `TopComb.BorelDiagonal.Gram.pullback_diag`).

For the complete `k`-skeleton on `2k + 3` vertices with an anchor vertex `v`, the anchored parity
`anchoredParity v k a f` is the oriented sum, over the disjoint pairs `s, t` of `(k + 1)`-sets
avoiding `v`, of `f` evaluated on the images of the boundaries of the cones `v * s` and `v * t`.

*  `TopComb.BorelDiagonal.Gram.complete_skeleton_C2`: if `T` carries a graded periodic diagonal
  class `u` of length `2k`, then the anchored parity of `u 0` is `1` for every such map of the
  complete `k`-skeleton on `2k + 3` vertices.
-/

@[expose] public section

noncomputable section
open Finset Finsupp
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.Gram
variable {V W : Type*} [LinearOrder V] [DecidableEq W]

/-- The chain-map equations are imposed only on actual source faces. No
extension of a chain map across higher-dimensional nonfaces is assumed. -/
def ChainMapOn (U : Set (Finset V)) (a : Chains V→ₗ[F] Chains W) : Prop :=
 ∀ s∈U, chainBd (a (e s))=a (chainBd (e s))

/-- A linear map of chains sending each face of `U` to a chain on faces of `T` of the same size. -/
def GradedMap (U : Set (Finset V)) (T : Set (Finset W)) (a : Chains V→ₗ[F] Chains W) : Prop :=
 ∀ s∈U, a (e s)∈chainGrade T s.card

/-- A linear map of chains sending disjoint faces of `U` to chains supported on pairwise disjoint
faces. -/
def DisjointMapOn (U : Set (Finset V)) (a : Chains V→ₗ[F] Chains W) : Prop :=
 ∀ s∈U, ∀ t∈U, Disjoint s t →
   ∀ s'∈(a (e s)).support, ∀ t'∈(a (e t)).support, Disjoint s' t'

variable {U : Set (Finset V)} {T : Set (Finset W)} {a : Chains V→ₗ[F] Chains W}

theorem delta_pullback_on (ha : ChainMapOn U a) (f : Cochain W) :
 EqOnFaces U (delta (pullback a f)) (pullback a (delta f)) := by
 intro s hs t ht
 change (∑ x∈s, linEval f (a (e (s.erase x))) (a (e t))) +
        (∑ y∈t, linEval f (a (e s)) (a (e (t.erase y)))) =
         linEval (delta f) (a (e s)) (a (e t))
 rw [linEval_delta,ha s hs,ha t ht,chainBd_e,chainBd_e,map_sum,map_sum,map_sum,map_sum,
     LinearMap.sum_apply]

omit [LinearOrder V] [DecidableEq W] in
theorem graded_pullback (ha : GradedMap U T a) (f : Cochain W) {q : ℕ}
 (hf : DegreeOn T q f) : DegreeOn U q (pullback a f) := by
 intro s hs t ht hdeg
 exact grade_eval_zero hf (ha s hs) (ha t ht) hdeg

omit [LinearOrder V] [DecidableEq W] in
theorem relative_pullback_on (ha : GradedMap U T a) (hd : DisjointMapOn U a)
 (f : Cochain W) (hf : RelativeOn T f) : RelativeOn U (pullback a f) := by
 intro s hs t ht hdis
 apply linEval_zero_of
 intro s' hs' t' ht'
 exact hf _ ((chainGrade_iff _ _ _).mp (ha s hs) s' hs').1
          _ ((chainGrade_iff _ _ _).mp (ha t ht) t' ht').1
          (hd s hs t ht hdis s' hs' t' ht')

omit [LinearOrder V] [DecidableEq W] in
theorem eval_pullback_on (ha : GradedMap U T a) {f g : Cochain W} (h : EqOnFaces T f g) :
 EqOnFaces U (pullback a f) (pullback a g) := by
 intro s hs t ht
 exact eval_on_eq T h _ _ (fun s' hs'=>((chainGrade_iff _ _ _).mp (ha s hs) s' hs').1)
    (fun t' ht'=>((chainGrade_iff _ _ _).mp (ha t ht) t' ht').1)

theorem pullback_lift (ha : ChainMapOn U a) (hg : GradedMap U T a) (hd : DisjointMapOn U a)
 {d : ℕ} {u : ℕ→Cochain W} (hu : PartialLift T d d u) :
 PartialLift U d d (fun i=>pullback a (u i)) := by
 refine ⟨fun i hi=>⟨relative_pullback_on hg hd _ (hu.1 i hi).1,
                  graded_pullback hg _ (hu.1 i hi).2⟩,?_,?_⟩
 · intro s hs t ht
   have h := delta_pullback_on ha (u 0) s hs t ht
   rw [h,eval_pullback_on hg hu.2.1 s hs t ht]
   exact linEval_zero_of _ _ _ (by simp)
 · intro i hi s hs t ht
   rw [delta_pullback_on ha (u (i+1)) s hs t ht,
       eval_pullback_on hg (hu.2.2 i hi) s hs t ht,norm_pullback]

theorem pullback_diag (ha : ChainMapOn U a) (hg : GradedMap U T a) (hd : DisjointMapOn U a)
 (hv : AugmentedVertices a) {d : ℕ} {u : ℕ→Cochain W}
 (hu : PartialLift T d d u) (hdiag : DiagonalData T u d) :
 DiagonalData U (fun i=>pullback a (u i)) d := by
 have h := pullback_lift ha hg hd hu
 refine ⟨fun i hi=>(h.1 i hi).1,h.2.1,h.2.2,?_⟩
 intro v hv'
 exact linEval_fixed_odd (hdiag.1 d (by omega)) hdiag.2.2.2 _
   ((chainGrade_iff _ _ _).mp (hg {v} hv')) (hv v).2

omit [LinearOrder V] [DecidableEq W] in
theorem map_actual_grade (hg : GradedMap U T a) {n : ℕ} {z : Chains V}
 (hz : z∈chainGrade U n) :
 a z∈chainGrade T n := by
 classical
 have hsum : z=∑ s∈z.support,z s • e s := by
   conv_lhs => rw [←Finsupp.sum_single z]
   unfold Finsupp.sum
   apply sum_congr rfl
   intro s hs; simp [e]
 rw [hsum,map_sum]
 apply Submodule.sum_mem
 intro s hs
 rw [map_smul]
 apply Submodule.smul_mem
 have h := (chainGrade_iff _ _ _).mp hz s hs
 exact h.2 ▸ hg s h.1

theorem map_actual_boundary (ha : ChainMapOn U a) {z : Chains V}
 (hz : ∀ s∈z.support,s∈U) :
 chainBd (a z)=a (chainBd z) := by
 classical
 have hsum : z=∑ s∈z.support,z s • e s := by
   conv_lhs => rw [←Finsupp.sum_single z]
   unfold Finsupp.sum
   apply sum_congr rfl
   intro s hs; simp [e]
 rw [hsum,map_sum,map_sum,map_sum,map_sum]
 apply sum_congr rfl
 intro s hs
 rw [map_smul,map_smul,map_smul,map_smul,ha _ (hz s hs)]

theorem map_actual_cycle (hg : GradedMap U T a) (ha : ChainMapOn U a) {k : ℕ}
 (z : cycles U k) :
 a z.val∈cycles T k :=
 ⟨map_actual_grade hg z.property.1,by
     change chainBd (a z.val)=0; rw [map_actual_boundary ha (cycle_support z),cycle_bd z,map_zero]⟩

omit [LinearOrder V] [DecidableEq W] in
theorem linEval_pullback_chains (a : Chains V→ₗ[F] Chains W) (f : Cochain W)
 (x y : Chains V) :
 linEval (pullback a f) x y=linEval f (a x) (a y) := by
 induction x using Finsupp.induction_linear with
 | zero => simp
 | add x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz]
 | single s r =>
   rw [←smul_single_one,←e,map_smul,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply]
   congr 1
   induction y using Finsupp.induction_linear with
   | zero => simp
   | add x z hx hz => simp only [map_add,hx,hz]
   | single t r =>
     rw [←smul_single_one,←e,map_smul,map_smul,map_smul,linEval_e]
     rfl

variable [Fintype V]
omit [Fintype V] in
theorem projection_top_anchor_zero (v : V) (k : ℕ) (hk : 0<k)
 (s : Finset V) (hs : s.card=k+1) (hv : v∈s) :
 coneProjection v k (e s)=0 := by
 rw [coneProjection_top v k hk s hs]
 have hh := cone_contract v (e s)
 rw [cone_e,ite_eq_left hv,map_zero,zero_add] at hh
 rw [hh]
 ext t
 exact sum_self_zmod2 (e s t)

omit [Fintype V] in
theorem projection_top_anchor_boundary (v : V) (k : ℕ) (hk : 0<k)
 (s : Finset V) (hs : s.card=k+1) (hv : v∉s) :
 coneProjection v k (e s)=chainBd (e (insert v s)) := by
 rw [coneProjection_top v k hk s hs]
 have hh := cone_contract v (e s)
 rw [cone_e,ite_eq_right hv] at hh
 conv_lhs => lhs; rw [← hh]
 -- cancel two copies of cone∂
 have hz : cone v (chainBd (e s))+cone v (chainBd (e s))=0 := by
   ext t
   exact sum_self_zmod2 _
 rw [add_assoc,hz,add_zero]

/-- The anchored parity: the oriented sum over disjoint pairs of `(k + 1)`-sets avoiding `v` of `f`
on the images of the boundaries of their cones from `v`. -/
@[nolint unusedArguments]
def anchoredParity (v : V) (k : ℕ) {W : Type*} [DecidableEq W]
 (a : Chains V→ₗ[F] Chains W) (f : Cochain W) : F :=
 ∑ s∈fixedSize (k+1), ∑ t∈fixedSize (k+1),
  if Disjoint s t ∧ v∉s∪t then orientation s t*
    linEval f (a (chainBd (e (insert v s)))) (a (chainBd (e (insert v t)))) else 0

theorem sumTop_anchored (v : V) (k : ℕ) (hk : 0<k)
 (a : Chains V→ₗ[F] Chains W) (f : Cochain W) :
 sumTop k (projected v k (fun _=>pullback a f) 0)=anchoredParity v k a f := by
 unfold sumTop anchoredParity
 apply sum_congr rfl
 intro s hs
 apply sum_congr rfl
 intro t ht
 have hsz := (mem_fixedSize _ _).mp hs
 have htz := (mem_fixedSize _ _).mp ht
 by_cases hd : Disjoint s t
 · rw [ite_eq_left hd]
   by_cases hv : v∈s∪t
   · rw [ite_eq_right (by tauto : ¬(Disjoint s t ∧ v∉s∪t))]
     rcases mem_union.mp hv with hv|hv
     · unfold projected pullback
       rw [projection_top_anchor_zero v k hk s hsz hv,map_zero,LinearMap.zero_apply,mul_zero]
     · unfold projected pullback
       rw [projection_top_anchor_zero v k hk t htz hv,map_zero,mul_zero]
   · rw [ite_eq_left ⟨hd,hv⟩]
     unfold projected pullback
     rw [projection_top_anchor_boundary v k hk s hsz (fun h=>hv (mem_union_left _ h)),
         projection_top_anchor_boundary v k hk t htz (fun h=>hv (mem_union_right _ h))]
     change orientation s t * linEval (pullback a f) (chainBd (e (insert v s))) (chainBd (e (insert
         v t))) = _
     rw [linEval_pullback_chains]
 · rw [ite_eq_right hd,ite_eq_right (by tauto : ¬(Disjoint s t ∧ v∉s∪t))]

/-- The actual odd anchored partition pairing, for any graded homological
almost embedding of the complete k-skeleton on 2k+3 vertices into a target
with its relative periodic diagonal class. All cycles are actual image
boundaries; the map is required on actual source faces only. -/
theorem complete_skeleton_C2 (v : V) (k : ℕ) (hk : 0<k)
 (hV : Fintype.card V=2*k+3)
 (ha : ChainMapOn (skeleton k) a) (hg : GradedMap (skeleton k) T a)
 (hd : DisjointMapOn (skeleton k) a) (hv : AugmentedVertices a)
 {u : ℕ→Cochain W} (hu : PartialLift T (2*k) (2*k) u)
 (hdiag : DiagonalData T u (2*k)) :
 anchoredParity v k a (u 0)=1 := by
 have h := complete_skeleton_projected_parity v k hk hV (pullback_lift ha hg hd hu)
     (pullback_diag ha hg hd hv hu hdiag)
 -- projected uses only layer zero, so replace its sequence by constant layer zero.
 change sumTop k (projected v k (fun _=>pullback a (u 0)) 0)=1 at h
 rwa [sumTop_anchored v k hk] at h

end TopComb.BorelDiagonal.Gram
