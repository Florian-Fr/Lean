module

public import TopComb.TransformationGroups.VectorBundle.Equivariant
public import TopComb.TransformationGroups.VectorBundle.Probes

/-!
# Whitney sums of two equivariant vector bundles

The Whitney sum `E ⊕ F` of two vector bundles over `X` (`TopVectorBundle.whitneySum`): its fibre
over `x` is `E_x × F_x`, and a map to its total space is continuous if and only if its projections
to `X`, `E` and `F` are. If `E` and `F` are `G`-vector bundles, so is `E ⊕ F`
(`EquivariantVectorBundle.whitneySum`; T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
Section I.9, p. 67). For the direct sum of a locally finite family see
`EquivariantVectorBundle.directSum`.

* `TopVectorBundle.continuous_add`: fibrewise sums of continuous maps are continuous.
* `EquivariantVectorBundle.whitneySumDesc`: two morphisms `E → D`, `F → D` define a morphism
  `E ⊕ F → D`, `(v, w) ↦ f v + g w`.
* `EquivariantVectorBundle.whitneySumCongr`: Whitney sums of isomorphic bundles are isomorphic.
-/

@[expose] public section

noncomputable section

open Bundle Set Topology CategoryTheory Function

namespace TopComb

universe u v v' w t

open LinearBundle

namespace TopVectorBundle

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]

/-! ### Fibrewise operations -/

/-- Fibrewise sums of continuous maps to the total space are continuous. -/
theorem continuous_add (E : TopVectorBundle.{u, v, w} 𝕜 X) {Z : Type*} [TopologicalSpace Z]
    {r : Z → X} (hr : Continuous r) {f g : ∀ z, E.Fiber (r z)}
    (hf : Continuous fun z => (⟨r z, f z⟩ : E.Total))
    (hg : Continuous fun z => (⟨r z, g z⟩ : E.Total)) :
    Continuous fun z => (⟨r z, f z + g z⟩ : E.Total) := by
  refine (E.continuous_sum (J := Bool) Finset.univ hr (fun _ _ => (1 : 𝕜))
    (fun _ _ => continuous_const) (fun b z => cond b (f z) (g z)) fun b _ => ?_).congr fun z => ?_
  · cases b
    · exact hg
    · exact hf
  · simp

/-- Fibrewise scalar multiples of continuous maps to the total space are continuous. -/
theorem continuous_smul (E : TopVectorBundle.{u, v, w} 𝕜 X) {Z : Type*} [TopologicalSpace Z]
    {r : Z → X} (hr : Continuous r) {a : Z → 𝕜} (ha : Continuous a) {f : ∀ z, E.Fiber (r z)}
    (hf : Continuous fun z => (⟨r z, f z⟩ : E.Total)) :
    Continuous fun z => (⟨r z, a z • f z⟩ : E.Total) := by
  refine (E.continuous_sum (J := Unit) Finset.univ hr (fun _ => a)
    (fun _ _ => ha) (fun _ => f) fun _ _ => hf).congr fun z => ?_
  simp

/-- The zero section is continuous. -/
theorem continuous_zero (E : TopVectorBundle.{u, v, w} 𝕜 X) :
    Continuous fun x : X => (⟨x, 0⟩ : E.Total) :=
  (E.continuous_sum (Z := X) (J := Empty) ∅ (r := id) continuous_id (fun _ _ => 0)
    (fun j => j.elim) (fun _ _ => 0) fun j => j.elim).congr fun x => by simp

/-- Fibrewise differences of continuous maps to the total space are continuous. -/
theorem continuous_sub (E : TopVectorBundle.{u, v, w} 𝕜 X) {Z : Type*} [TopologicalSpace Z]
    {r : Z → X} (hr : Continuous r) {f g : ∀ z, E.Fiber (r z)}
    (hf : Continuous fun z => (⟨r z, f z⟩ : E.Total))
    (hg : Continuous fun z => (⟨r z, g z⟩ : E.Total)) :
    Continuous fun z => (⟨r z, f z - g z⟩ : E.Total) :=
  (E.continuous_add hr hf (E.continuous_smul hr (a := fun _ => (-1 : 𝕜)) continuous_const hg)).congr
    fun z => by simp [sub_eq_add_neg]

/-! ### The Whitney sum -/

section WhitneySum

variable (E F : TopVectorBundle.{u, v, w} 𝕜 X)

/-- The two summands of a Whitney sum, as a family. -/
abbrev summands (b : Bool) : TopVectorBundle.{u, v, w} 𝕜 X :=
  cond b E F

/-- The projections of `E_x × F_x` to the summands. -/
def summandProj : ∀ (b : Bool) (x : X), E.Fiber x × F.Fiber x →ₗ[𝕜] (summands E F b).Fiber x
  | true, x => LinearMap.fst 𝕜 (E.Fiber x) (F.Fiber x)
  | false, x => LinearMap.snd 𝕜 (E.Fiber x) (F.Fiber x)

variable [CompleteSpace 𝕜]

/-- **The Whitney sum** `E ⊕ F` of two vector bundles over `X`. Its fibre over `x` is
`E_x × F_x`, and the topology is the coarsest one for which the projections to `X`, `E` and `F` are
continuous. -/
def whitneySum : TopVectorBundle.{u, v, w} 𝕜 X :=
  ofProbes (summands E F) (A := fun x => E.Fiber x × F.Fiber x) (summandProj E F)
    (fun _ _ h => Prod.ext (h true) (h false)) fun x => by
      obtain ⟨c, hc, -⟩ := E.exists_localFrame_fiber x
      obtain ⟨d, hd, -⟩ := F.exists_localFrame_fiber x
      refine ⟨c.base ∩ d.base, c.isOpen_base.inter d.isOpen_base, ⟨hc, hd⟩,
        fun b => match b with
          | true => c
          | false => d, fun b => ?_, fun y hy =>
        ⟨(c.equivAt hy.1).prodCongr (d.equivAt hy.2), fun b a => ?_⟩⟩
      · cases b
        · exact inter_subset_right
        · exact inter_subset_left
      · cases b <;> rfl

/-- The projection `E ⊕ F → E`. -/
def whitneyFst (e : (E.whitneySum F).Total) : E.Total :=
  ⟨e.proj, (show E.Fiber e.proj × F.Fiber e.proj from e.2).1⟩

/-- The projection `E ⊕ F → F`. -/
def whitneySnd (e : (E.whitneySum F).Total) : F.Total :=
  ⟨e.proj, (show E.Fiber e.proj × F.Fiber e.proj from e.2).2⟩

@[simp]
theorem whitneyFst_mk (x : X) (a : E.Fiber x × F.Fiber x) :
    E.whitneyFst F ⟨x, a⟩ = ⟨x, a.1⟩ :=
  rfl

@[simp]
theorem whitneySnd_mk (x : X) (a : E.Fiber x × F.Fiber x) :
    E.whitneySnd F ⟨x, a⟩ = ⟨x, a.2⟩ :=
  rfl

variable {E F}

/-- A map to `E ⊕ F` is continuous if and only if its projections to `X`, `E` and `F` are. -/
theorem continuous_whitneySum_iff {Z : Type*} [TopologicalSpace Z]
    {T : Z → (E.whitneySum F).Total} :
    Continuous T ↔ Continuous (fun z => (T z).proj) ∧ Continuous (fun z => E.whitneyFst F (T z)) ∧
      Continuous fun z => E.whitneySnd F (T z) := by
  refine (continuous_probeTopology_iff (summands E F) (A := fun x => E.Fiber x × F.Fiber x)
    (summandProj E F)).trans (and_congr Iff.rfl ⟨fun h => ⟨h true, h false⟩, fun h b => ?_⟩)
  cases b
  · exact h.2
  · exact h.1

variable (E F) in
theorem continuous_whitneyFst : Continuous (E.whitneyFst F) :=
  (continuous_whitneySum_iff.1 continuous_id).2.1

variable (E F) in
theorem continuous_whitneySnd : Continuous (E.whitneySnd F) :=
  (continuous_whitneySum_iff.1 continuous_id).2.2

theorem whitneySum_ext {e e' : (E.whitneySum F).Total} (hp : e.proj = e'.proj)
    (h : E.whitneyFst F e = E.whitneyFst F e') (h' : E.whitneySnd F e = E.whitneySnd F e') :
    e = e' := by
  obtain ⟨x, a⟩ := e
  obtain ⟨x', a'⟩ := e'
  obtain rfl : x = x' := hp
  exact congrArg (TotalSpace.mk x) (Prod.ext (TotalSpace.mk_injective (F := Unit) x h)
    (TotalSpace.mk_injective (F := Unit) x h'))

/-- Two continuous maps to `E` and `F` over the same map to `X` define a continuous map to
`E ⊕ F`. -/
theorem continuous_whitneySum_mk {Z : Type*} [TopologicalSpace Z] {r : Z → X} (hr : Continuous r)
    {f : ∀ z, E.Fiber (r z)} {g : ∀ z, F.Fiber (r z)}
    (hf : Continuous fun z => (⟨r z, f z⟩ : E.Total))
    (hg : Continuous fun z => (⟨r z, g z⟩ : F.Total)) :
    Continuous fun z => (⟨r z, (f z, g z)⟩ : (E.whitneySum F).Total) :=
  continuous_whitneySum_iff.2 ⟨hr, hf, hg⟩

end WhitneySum

end TopVectorBundle

/-! ### Equivariant Whitney sums -/

namespace EquivariantVectorBundle

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {G : Type t} [Group G]
  [TopologicalSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X]

section WhitneySum

variable (E F : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X)

/-- The action on the Whitney sum: `g (v, w) = (g v, g w)`. -/
def whitneySMul (g : G) (e : (E.toTopVectorBundle.whitneySum F.toTopVectorBundle).Total) :
    (E.toTopVectorBundle.whitneySum F.toTopVectorBundle).Total :=
  ⟨g • e.proj, ((E.linearAt_smul g e.proj).choose.prodMap (F.linearAt_smul g e.proj).choose :
    E.Fiber e.proj × F.Fiber e.proj →ₗ[𝕜] _) e.2⟩

theorem whitneyFst_whitneySMul (g : G)
    (e : (E.toTopVectorBundle.whitneySum F.toTopVectorBundle).Total) :
    E.whitneyFst F.toTopVectorBundle (whitneySMul E F g e) =
      (g • E.whitneyFst F.toTopVectorBundle e : E.Total) :=
  ((E.linearAt_smul g e.proj).choose_spec _).symm

theorem whitneySnd_whitneySMul (g : G)
    (e : (E.toTopVectorBundle.whitneySum F.toTopVectorBundle).Total) :
    E.whitneySnd F.toTopVectorBundle (whitneySMul E F g e) =
      (g • E.whitneySnd F.toTopVectorBundle e : F.Total) :=
  ((F.linearAt_smul g e.proj).choose_spec _).symm

/-- The action of `G` on the Whitney sum. -/
abbrev whitneyAction : MulAction G (E.toTopVectorBundle.whitneySum F.toTopVectorBundle).Total where
  smul := whitneySMul E F
  one_smul e := TopVectorBundle.whitneySum_ext (one_smul G e.proj)
    ((whitneyFst_whitneySMul E F 1 e).trans (one_smul G _))
    ((whitneySnd_whitneySMul E F 1 e).trans (one_smul G _))
  mul_smul g h e := TopVectorBundle.whitneySum_ext (mul_smul g h e.proj)
    ((whitneyFst_whitneySMul E F (g * h) e).trans ((mul_smul g h _).trans
      (Eq.trans (congrArg (g • ·) (whitneyFst_whitneySMul E F h e).symm)
        (whitneyFst_whitneySMul E F g (whitneySMul E F h e)).symm)))
    ((whitneySnd_whitneySMul E F (g * h) e).trans ((mul_smul g h _).trans
      (Eq.trans (congrArg (g • ·) (whitneySnd_whitneySMul E F h e).symm)
        (whitneySnd_whitneySMul E F g (whitneySMul E F h e)).symm)))

variable [ContinuousSMul G X]

/-- **The Whitney sum** `E ⊕ F` of two `G`-vector bundles over `X`, with the diagonal action
(tom Dieck, *Transformation Groups*, p. 67). -/
def whitneySum : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X :=
  letI := whitneyAction E F
  { E.toTopVectorBundle.whitneySum F.toTopVectorBundle with
    mulAction := whitneyAction E F
    continuousSMul := ⟨by
      refine TopVectorBundle.continuous_whitneySum_iff.2 ⟨?_, ?_, ?_⟩
      · exact continuous_fst.smul ((E.toTopVectorBundle.whitneySum
          F.toTopVectorBundle).continuous_proj.comp continuous_snd)
      · exact (continuous_fst.smul ((TopVectorBundle.continuous_whitneyFst _ _).comp
          continuous_snd)).congr fun p => (whitneyFst_whitneySMul E F p.1 p.2).symm
      · exact (continuous_fst.smul ((TopVectorBundle.continuous_whitneySnd _ _).comp
          continuous_snd)).congr fun p => (whitneySnd_whitneySMul E F p.1 p.2).symm⟩
    linearAt_smul := fun g x => ⟨((E.linearAt_smul g x).choose.prodMap
      (F.linearAt_smul g x).choose : E.Fiber x × F.Fiber x →ₗ[𝕜] _), fun _ => rfl⟩ }

/-- The projection `E ⊕ F → E`. -/
def sumFst (e : (E.whitneySum F).Total) : E.Total :=
  E.whitneyFst F.toTopVectorBundle e

/-- The projection `E ⊕ F → F`. -/
def sumSnd (e : (E.whitneySum F).Total) : F.Total :=
  E.whitneySnd F.toTopVectorBundle e

@[simp]
theorem sumFst_mk (x : X) (a : E.Fiber x × F.Fiber x) : E.sumFst F ⟨x, a⟩ = ⟨x, a.1⟩ :=
  rfl

@[simp]
theorem sumSnd_mk (x : X) (a : E.Fiber x × F.Fiber x) : E.sumSnd F ⟨x, a⟩ = ⟨x, a.2⟩ :=
  rfl

@[simp]
theorem sumFst_smul (g : G) (e : (E.whitneySum F).Total) :
    E.sumFst F (g • e) = g • E.sumFst F e :=
  whitneyFst_whitneySMul E F g e

@[simp]
theorem sumSnd_smul (g : G) (e : (E.whitneySum F).Total) :
    E.sumSnd F (g • e) = g • E.sumSnd F e :=
  whitneySnd_whitneySMul E F g e

theorem continuous_sumFst : Continuous (E.sumFst F) :=
  TopVectorBundle.continuous_whitneyFst _ _

theorem continuous_sumSnd : Continuous (E.sumSnd F) :=
  TopVectorBundle.continuous_whitneySnd _ _

variable {E F}

theorem sum_ext {e e' : (E.whitneySum F).Total} (hp : e.proj = e'.proj)
    (h : E.sumFst F e = E.sumFst F e') (h' : E.sumSnd F e = E.sumSnd F e') : e = e' :=
  TopVectorBundle.whitneySum_ext hp h h'

theorem continuous_sum_iff {Z : Type*} [TopologicalSpace Z] {T : Z → (E.whitneySum F).Total} :
    Continuous T ↔ Continuous (fun z => (T z).proj) ∧ Continuous (fun z => E.sumFst F (T z)) ∧
      Continuous fun z => E.sumSnd F (T z) :=
  TopVectorBundle.continuous_whitneySum_iff

end WhitneySum

/-! ### Morphisms of Whitney sums -/

section Morphisms

variable [ContinuousSMul G X] {E F D E' F' : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X}

omit [CompleteSpace 𝕜] [ContinuousSMul G X] in
/-- Translation by `g` is additive on the fibres. -/
theorem smul_mk_add (D : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) (g : G) (x : X)
    {v v' : D.Fiber x} {w w' : D.Fiber (g • x)} (hv : g • (⟨x, v⟩ : D.Total) = ⟨g • x, w⟩)
    (hv' : g • (⟨x, v'⟩ : D.Total) = ⟨g • x, w'⟩) :
    g • (⟨x, v + v'⟩ : D.Total) = ⟨g • x, w + w'⟩ := by
  obtain ⟨L, hL⟩ := D.linearAt_smul g x
  have h1 := TotalSpace.mk_injective (F := Unit) _ ((hL v).symm.trans hv)
  have h2 := TotalSpace.mk_injective (F := Unit) _ ((hL v').symm.trans hv')
  exact (hL _).trans (by rw [map_add, h1, h2])

omit [CompleteSpace 𝕜] [ContinuousSMul G X] in
/-- The value of a morphism at a translate, in terms of the maps of the fibres. -/
theorem mk_fiberMap_smul (f : E ⟶ F) (g : G) (x : X) {v : E.Fiber x} {w : E.Fiber (g • x)}
    (h : g • (⟨x, v⟩ : E.Total) = ⟨g • x, w⟩) :
    g • (⟨x, fiberMap f x v⟩ : F.Total) = ⟨g • x, fiberMap f (g • x) w⟩ := by
  rw [← total_mk, ← total_mk, ← h, total_smul]

/-- **The morphism `E ⊕ F → D`** defined by two morphisms: `(v, w) ↦ f v + g w`. -/
def whitneySumDesc (f : E ⟶ D) (g : F ⟶ D) : E.whitneySum F ⟶ D :=
  homMk (fun e => ⟨e.proj, fiberMap f e.proj (show E.Fiber e.proj × F.Fiber e.proj from e.2).1 +
      fiberMap g e.proj (show E.Fiber e.proj × F.Fiber e.proj from e.2).2⟩)
    (D.toTopVectorBundle.continuous_add (E.whitneySum F).continuous_proj
      ((continuous_total f).comp (E.continuous_sumFst F))
      ((continuous_total g).comp (E.continuous_sumSnd F)))
    (fun x => ⟨(fiberMap f x).coprod (fiberMap g x), fun _ => rfl⟩)
    fun a e => by
      obtain ⟨x, p⟩ := e
      obtain ⟨v, hv⟩ := E.linearAt_smul a x
      obtain ⟨w, hw⟩ := F.linearAt_smul a x
      have h1 : (a • ⟨x, p⟩ : (E.whitneySum F).Total) = ⟨a • x, (v p.1, w p.2)⟩ :=
        sum_ext rfl ((E.sumFst_smul F a _).trans (hv _)) ((E.sumSnd_smul F a _).trans (hw _))
      rw [h1]
      exact (D.smul_mk_add a x (mk_fiberMap_smul f a x (hv p.1))
        (mk_fiberMap_smul g a x (hw p.2))).symm

@[simp]
theorem total_whitneySumDesc (f : E ⟶ D) (g : F ⟶ D) (x : X) (p : E.Fiber x × F.Fiber x) :
    total (whitneySumDesc f g) ⟨x, p⟩ = ⟨x, fiberMap f x p.1 + fiberMap g x p.2⟩ :=
  total_homMk ..

theorem fiberMap_whitneySumDesc (f : E ⟶ D) (g : F ⟶ D) (x : X) (p : E.Fiber x × F.Fiber x) :
    fiberMap (whitneySumDesc f g) x p = fiberMap f x p.1 + fiberMap g x p.2 :=
  TotalSpace.mk_injective (F := Unit) x (total_whitneySumDesc f g x p)

variable (E F) in
/-- The inclusion `E → E ⊕ F`, `v ↦ (v, 0)`. -/
def whitneySumInl : E ⟶ E.whitneySum F :=
  homMk (fun e => ⟨e.proj, (e.2, 0)⟩)
    (TopVectorBundle.continuous_whitneySum_mk E.continuous_proj continuous_id
      (F.toTopVectorBundle.continuous_zero.comp E.continuous_proj))
    (fun x => ⟨LinearMap.inl 𝕜 (E.Fiber x) (F.Fiber x), fun _ => rfl⟩)
    fun a e => by
      obtain ⟨L, hL⟩ := F.linearAt_smul a e.proj
      refine sum_ext (E.proj_smul a e) (E.sumFst_smul F a ⟨e.proj, (e.2, 0)⟩).symm ?_
      rw [sumSnd_smul]
      refine Eq.trans ?_ (hL 0).symm
      rw [map_zero, ← E.proj_smul a e]
      rfl

variable (E F) in
/-- The inclusion `F → E ⊕ F`, `w ↦ (0, w)`. -/
def whitneySumInr : F ⟶ E.whitneySum F :=
  homMk (fun e => ⟨e.proj, (0, e.2)⟩)
    (TopVectorBundle.continuous_whitneySum_mk F.continuous_proj
      (E.toTopVectorBundle.continuous_zero.comp F.continuous_proj) continuous_id)
    (fun x => ⟨LinearMap.inr 𝕜 (E.Fiber x) (F.Fiber x), fun _ => rfl⟩)
    fun a e => by
      obtain ⟨L, hL⟩ := E.linearAt_smul a e.proj
      refine sum_ext (F.proj_smul a e) ?_ (E.sumSnd_smul F a ⟨e.proj, (0, e.2)⟩).symm
      rw [sumFst_smul]
      refine Eq.trans ?_ (hL 0).symm
      rw [map_zero, ← F.proj_smul a e]
      rfl

@[simp]
theorem total_whitneySumInl (x : X) (v : E.Fiber x) :
    total (E.whitneySumInl F) ⟨x, v⟩ = ⟨x, (v, 0)⟩ :=
  total_homMk ..

@[simp]
theorem total_whitneySumInr (x : X) (w : F.Fiber x) :
    total (E.whitneySumInr F) ⟨x, w⟩ = ⟨x, (0, w)⟩ :=
  total_homMk ..

theorem fiberMap_whitneySumInl (x : X) (v : E.Fiber x) :
    fiberMap (E.whitneySumInl F) x v = (v, 0) :=
  TotalSpace.mk_injective (F := Unit) (E := (E.whitneySum F).Fiber) x (total_whitneySumInl x v)

theorem fiberMap_whitneySumInr (x : X) (w : F.Fiber x) :
    fiberMap (E.whitneySumInr F) x w = (0, w) :=
  TotalSpace.mk_injective (F := Unit) (E := (E.whitneySum F).Fiber) x (total_whitneySumInr x w)

/-- **A Whitney sum decomposition**: if `f : E → D` and `g : F → D` are morphisms such that
`(v, w) ↦ f v + g w` is bijective on each fibre, then `E ⊕ F ≅ D`. -/
def whitneySumIso (f : E ⟶ D) (g : F ⟶ D)
    (h : ∀ x, Bijective fun p : E.Fiber x × F.Fiber x => fiberMap f x p.1 + fiberMap g x p.2) :
    E.whitneySum F ≅ D :=
  isoOfBijective (whitneySumDesc f g) fun x => by
    have h1 : ⇑(fiberMap (whitneySumDesc f g) x) =
        fun p : E.Fiber x × F.Fiber x => fiberMap f x p.1 + fiberMap g x p.2 :=
      funext (fiberMap_whitneySumDesc f g x)
    rw [h1]
    exact h x

private theorem bijective_of_forall_eq {α β : Type*} {f g : α → β} (h : ∀ a, f a = g a)
    (hg : Bijective g) : Bijective f :=
  funext h ▸ hg

/-- Whitney sums of isomorphic `G`-vector bundles are isomorphic. -/
def whitneySumCongr (i : E ≅ E') (j : F ≅ F') : E.whitneySum F ≅ E'.whitneySum F' :=
  whitneySumIso (i.hom ≫ E'.whitneySumInl F') (j.hom ≫ E'.whitneySumInr F') fun x => by
    have h1 := bijective_fiberMap_iff.2 (linearEquivAt_iso i x)
    have h2 := bijective_fiberMap_iff.2 (linearEquivAt_iso j x)
    refine bijective_of_forall_eq (fun p => ?_) (h1.prodMap h2)
    obtain ⟨v, w⟩ := p
    refine (congrArg₂ (· + ·) (fiberMap_whitneySumInl x (fiberMap i.hom x v))
      (fiberMap_whitneySumInr x (fiberMap j.hom x w))).trans ?_
    exact Prod.ext (add_zero _) (zero_add _)

/-- `E ⊕ F ≅ F ⊕ E`. -/
def whitneySumComm (E F : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) :
    E.whitneySum F ≅ F.whitneySum E :=
  whitneySumIso (F.whitneySumInr E) (F.whitneySumInl E) fun x => by
    refine bijective_of_forall_eq (fun p => ?_) (Equiv.prodComm (E.Fiber x) (F.Fiber x)).bijective
    obtain ⟨v, w⟩ := p
    refine (congrArg₂ (· + ·) (fiberMap_whitneySumInr x v) (fiberMap_whitneySumInl x w)).trans ?_
    exact Prod.ext (zero_add _) (add_zero _)

end Morphisms

end EquivariantVectorBundle

end TopComb
