module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex
public import TopComb.Trisp.Cone
public import TopComb.Trisp.Realization

/-!
# The cone over a trisp is contractible

Every point of the space of the cone over a trisp moves on a segment to the apex. These paths form a
homotopy from the identity to a constant map (`TopComb.GluingData.contractibleSpace_cone`).

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 2.3.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Opposite Convexity unitInterval

open scoped Simplicial

namespace TopComb.GluingData

/-- The point that divides the segment from the point `x` of a simplex to the vertex `p` in the
ratio `t : 1 - t`. -/
def towardsVertex {M : Type*} (p : M) (t : I) (x : StdSimplex ℝ M) : StdSimplex ℝ M :=
  convexCombPair (R := ℝ) (σ t) t (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) x
    (.single p)

/-- The point on the segment depends continuously on the ratio and the point. -/
theorem continuous_towardsVertex {M : Type*} (p : M) :
    Continuous fun z : I × StdSimplex ℝ M => towardsVertex p z.1 z.2 :=
  StdSimplex.continuous_uncurry_convexCombPair (.single p)

/-- The segment starts at `x`. -/
@[simp]
theorem towardsVertex_zero {M : Type*} (p : M) (x : StdSimplex ℝ M) : towardsVertex p 0 x = x := by
  simp [towardsVertex]

/-- The segment ends at `p`. -/
@[simp]
theorem towardsVertex_one {M : Type*} (p : M) (x : StdSimplex ℝ M) :
    towardsVertex p 1 x = .single p := by
  simp [towardsVertex]

/-- Affine maps given by maps of the vertices preserve segments. -/
theorem map_towardsVertex {M N : Type*} (g : M → N) (p : M) (t : I) (x : StdSimplex ℝ M) :
    (towardsVertex p t x).map g = towardsVertex (g p) t (x.map g) := by
  rw [towardsVertex, (StdSimplex.isAffineMap_map ℝ g).map_convexCombPair, StdSimplex.map_single]
  rfl

variable {L : GluingData.{u}} {B : Set (L.Simplex 0)}

/-- The point `x` of the face of `s` along `f` is the point `f x` of `s`. -/
theorem point_faceEmb {S : GluingData.{u}} {m n : ℕ} (f : Fin (m + 1) ↪o Fin (n + 1))
    (s : S.Simplex n) (x : StdSimplex ℝ (Fin (m + 1))) :
    point (faceEmb f s) x = point s (x.map f) :=
  (congrArg (point · x) (faceEmb_eq_face f s)).trans (point_face _ s x)

/-- The segments to a vertex of a simplex depend continuously on the starting point. -/
theorem continuous_point_towardsVertex {S : GluingData.{u}} {m n : ℕ} (d : S.Simplex n)
    (p : Fin (n + 1)) (f : Fin (m + 1) → Fin (n + 1)) :
    Continuous fun q : StdSimplex ℝ (Fin (m + 1)) × I =>
      point d (towardsVertex p q.2 (q.1.map f)) := by
  have h1 : Continuous fun x : StdSimplex ℝ (Fin (m + 1)) => x.map f :=
    StdSimplex.continuous_map ℝ f
  have h2 := (continuous_towardsVertex p).comp
    (continuous_snd (X := StdSimplex ℝ (Fin (m + 1))).prodMk (h1.comp continuous_fst))
  exact (continuous_point d).comp h2

/-- `IsConeMove c x t z` states that the point `z` of the cone arises when the point `x` of the
simplex `c` moves on the segment to the apex, by the fraction `t`. -/
def IsConeMove {n : ℕ} (c : (L.cone B).Simplex n) (x : StdSimplex ℝ (Fin (n + 1)))
    (z : I → (L.cone B).Space) : Prop :=
  ∃ (N : ℕ) (d : (L.cone B).Simplex N) (p : Fin (N + 1)) (f : Fin (n + 1) ↪o Fin (N + 1)),
    ConeSimplex.apex d p ∧ faceEmb f d = c ∧ ∀ t, z t = point d (towardsVertex p t (x.map f))

/-- The points of a simplex of the cone move to the apex, continuously in the simplex. -/
theorem IsConeMove.exists (hB : L.IsCut B) {n : ℕ} (c : (L.cone B).Simplex n) :
    ∃ z : StdSimplex ℝ (Fin (n + 1)) → I → (L.cone B).Space,
      Continuous (fun q : StdSimplex ℝ (Fin (n + 1)) × I => z q.1 q.2) ∧
        ∀ x, IsConeMove c x (z x) := by
  have key {N : ℕ} (d : (L.cone B).Simplex N) (p : Fin (N + 1))
      (f : Fin (n + 1) ↪o Fin (N + 1)) (hd : ConeSimplex.apex d p) (h : faceEmb f d = c) :
      ∃ z : StdSimplex ℝ (Fin (n + 1)) → I → (L.cone B).Space,
        Continuous (fun q : StdSimplex ℝ (Fin (n + 1)) × I => z q.1 q.2) ∧
          ∀ x, IsConeMove c x (z x) :=
    ⟨fun x t => point d (towardsVertex p t (x.map f)), continuous_point_towardsVertex d p f,
      fun x => ⟨N, d, p, f, hd, h, fun _ => rfl⟩⟩
  by_cases h : ∃ p, ConeSimplex.apex c p
  · obtain ⟨p, hp⟩ := h
    exact key c p (.refl _) hp (faceEmb_refl c)
  · obtain ⟨s, hs⟩ := ConeSimplex.exists_eq_base c (not_exists.mp h)
    exact key (coneInsert hB s) (cutPosition hB s) (Fin.succAboveOrderEmb _) rfl
      ((ConeSimplex.restrict_succAbove_coneInsert hB s).trans hs)

/-- The path of a point to the apex does not depend on the choice of a simplex with the apex. -/
theorem IsConeMove.unique (hB : L.IsCut B) {n : ℕ} {c : (L.cone B).Simplex n}
    {x : StdSimplex ℝ (Fin (n + 1))} {z z' : I → (L.cone B).Space} (h : IsConeMove c x z)
    (h' : IsConeMove c x z') : z = z' := by
  by_cases hc : ∃ p, ConeSimplex.apex c p
  · obtain ⟨q, hq⟩ := hc
    have key {z : I → (L.cone B).Space} (h : IsConeMove c x z) :
        z = fun t => point c (towardsVertex q t x) := by
      obtain ⟨N, d, p, f, hd, rfl, hz⟩ := h
      obtain rfl : p = f q := ConeSimplex.eq_of_apex d _ _ hd hq
      funext t
      rw [hz, point_faceEmb, map_towardsVertex]
    rw [key h, key h']
  · obtain ⟨s, hs⟩ := ConeSimplex.exists_eq_base c (not_exists.mp hc)
    have key {z : I → (L.cone B).Space} (h : IsConeMove c x z) :
        z = fun t => point (S := L.cone B) (coneInsert hB s) (towardsVertex (cutPosition hB s) t
          (x.map (cutPosition hB s).succAbove)) := by
      obtain ⟨N, d, p, f, hd, hf, hz⟩ := h
      obtain ⟨g, hg, hgp, hgf⟩ :=
        ConeSimplex.exists_restrict_eq_coneInsert hB d hd f s (hf.trans hs.symm)
      funext t
      rw [hz, ← hg, ← hgp]
      refine .trans ?_ (point_faceEmb (S := L.cone B) g d _).symm
      rw [map_towardsVertex, StdSimplex.map_map]
      exact congrArg (fun f => point d (towardsVertex _ t (x.map f))) (funext fun i => (hgf i).symm)
    rw [key h, key h']

/-- The paths are compatible with the gluing maps. -/
theorem IsConeMove.of_faceEmb {m n : ℕ} {c : (L.cone B).Simplex n} (f : Fin (m + 1) ↪o Fin (n + 1))
    {x : StdSimplex ℝ (Fin (m + 1))} {z : I → (L.cone B).Space} (h : IsConeMove c (x.map f) z) :
    IsConeMove (faceEmb f c) x z := by
  obtain ⟨N, d, p, g, hd, rfl, hz⟩ := h
  refine ⟨N, d, p, f.trans g, hd, faceEmb_trans f g d, fun t => ?_⟩
  rw [hz, StdSimplex.map_map]
  rfl

/-- The path of a point of the cone to the apex. -/
def conePath (hB : L.IsCut B) : (L.cone B).Space ⟶ TopCat.of C(I, (L.cone B).Space) :=
  spaceDesc (fun n c => ⟨fun x => ⟨(IsConeMove.exists hB c).choose x,
      (IsConeMove.exists hB c).choose_spec.1.comp (continuous_const.prodMk continuous_id)⟩,
      ContinuousMap.continuous_of_continuous_uncurry _ (IsConeMove.exists hB c).choose_spec.1⟩)
    fun m n f _ c x => ContinuousMap.ext fun t => congrFun (IsConeMove.unique hB
      ((IsConeMove.exists hB (face f c)).choose_spec.2 x) (by
        have hf : StrictMono f.toOrderHom := f.toOrderHom.monotone.strictMono_of_injective
          (SimplexCategory.mono_iff_injective.mp ‹_›)
        have h := (IsConeMove.exists hB c).choose_spec.2 (x.map f.toOrderHom)
        have h' := IsConeMove.of_faceEmb (OrderEmbedding.ofStrictMono _ hf) h
        rwa [faceEmb_eq_face] at h')) t

/-- The path given by `conePath` is the segment to the apex. -/
theorem isConeMove_conePath (hB : L.IsCut B) {n : ℕ} (c : (L.cone B).Simplex n)
    (x : StdSimplex ℝ (Fin (n + 1))) : IsConeMove c x (conePath hB (point c x)) := by
  rw [conePath, spaceDesc_point]
  exact (IsConeMove.exists hB c).choose_spec.2 x

variable (L B) in
/-- The apex, as a point of the space of the cone. -/
def apexPoint : (L.cone B).Space := point (S := L.cone B) (coneApex L B) (.single 0)

/-- **The cone over a trisp is contractible**, also over the empty trisp. -/
theorem contractibleSpace_cone (hB : L.IsCut B) : ContractibleSpace (L.cone B).Space := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨apexPoint L B, ⟨⟨⟨fun q => conePath hB q.2 q.1, ?_⟩, fun z => ?_, fun z => ?_⟩⟩⟩
  · exact continuous_eval.comp (((conePath hB).hom.continuous.comp continuous_snd).prodMk
      continuous_fst)
  · obtain ⟨n, c, x, rfl⟩ := exists_point z
    obtain ⟨N, d, p, f, hd, rfl, hz⟩ := isConeMove_conePath hB c x
    exact (hz 0).trans ((congrArg (point d) (towardsVertex_zero _ _)).trans
      (point_faceEmb f d x).symm)
  · obtain ⟨n, c, x, rfl⟩ := exists_point z
    obtain ⟨N, d, p, f, hd, rfl, hz⟩ := isConeMove_conePath hB c x
    refine (hz 1).trans ((congrArg (point d) (towardsVertex_one _ _)).trans ?_)
    let e : Fin (0 + 1) ↪o Fin (N + 1) := OrderEmbedding.ofStrictMono (fun _ => p) fun a b h => by
      omega
    have he : faceEmb e d = coneApex L B := ConeSimplex.eq_coneApex (p := 0) _ hd
    have h1 := point_faceEmb e d (.single 0)
    rw [StdSimplex.map_single, he] at h1
    exact h1.symm

end TopComb.GluingData
