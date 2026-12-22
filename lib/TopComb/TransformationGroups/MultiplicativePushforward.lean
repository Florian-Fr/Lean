module

public import TopComb.TransformationGroups.Coinduction

/-!
# Multiplicative pushforward of spaces over discrete G-sets

For equivariant maps `q : X → A` and `f : A → B`, the fibre of `f₍ₘ₎ X` at `b` is the product of
the fibres of `q` indexed by `f⁻¹(b)`. Give the total space the disjoint union topology. The action
of `g` carries the coordinate at `a` to the coordinate at `g • a`. It is continuous for continuous
actions on discrete `A` and `B` when `A` is finite.

`MultiplicativePushforward.baseChange` is the canonical equivariant homeomorphism over `D`
for the pullback of `f` along `p : D → B`, where `D` is discrete. It identifies the products by
matching the coordinate `a` above `p d` with the coordinate `(a, d)` above `d`.
`MultiplicativePushforward.baseChange_natural` gives naturality in the space over `A`.
See T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), I (4.13), p. 36.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb

variable {G A B X : Type*} [Group G] [MulAction G A] [MulAction G B] [MulAction G X]
  {f : A → B} {q : X → A}
  (hf : ∀ (g : G) (a : A), f (g • a) = g • f a)
  (hq : ∀ (g : G) (x : X), q (g • x) = g • q x)

/-- The product of the fibres `Xₐ` over all `a` with `f a = b`. -/
abbrev FiberSections (f : A → B) (q : X → A) (b : B) :=
  ∀ a : {a // f a = b}, {x // q x = a.1}

/-- Multiplicative pushforward along `f` of the `G`-space `X` over `A`. -/
def MultiplicativePushforward (_hf : ∀ (g : G) (a : A), f (g • a) = g • f a)
    (_hq : ∀ (g : G) (x : X), q (g • x) = g • q x) :=
  Σ b, FiberSections f q b

namespace MultiplicativePushforward

variable {hf hq}

/-- The projection to the base. -/
def proj (z : MultiplicativePushforward hf hq) : B := z.1

/-- Equality is tested at the base and at each common index. -/
theorem ext {z w : MultiplicativePushforward hf hq} (h : z.1 = w.1)
    (he : ∀ (a : A) (ha : f a = z.1) (ha' : f a = w.1),
      (z.2 ⟨a, ha⟩).1 = (w.2 ⟨a, ha'⟩).1) : z = w := by
  obtain ⟨b, u⟩ := z
  obtain ⟨c, v⟩ := w
  change b = c at h
  subst c
  exact congrArg (Sigma.mk b) (funext fun a => Subtype.ext (he a.1 a.2 a.2))

private theorem eval_eq {b : B} (u : FiberSections f q b)
    {i j : {a // f a = b}} (h : i.1 = j.1) : (u i).1 = (u j).1 :=
  congrArg (fun k => (u k).1) (Subtype.ext h)

variable (hf hq) in
/-- Translate the base by `g` and the coordinates by the diagonal action. -/
def act (g : G) (z : MultiplicativePushforward hf hq) :
    MultiplicativePushforward hf hq :=
  ⟨g • z.1, fun a =>
    ⟨g • (z.2 ⟨g⁻¹ • a.1, by rw [hf, a.2, inv_smul_smul]⟩).1, by
      rw [hq]
      exact (congrArg (g • ·) (z.2 ⟨g⁻¹ • a.1, by rw [hf, a.2, inv_smul_smul]⟩).2).trans
        (smul_inv_smul g a.1)⟩⟩

instance : MulAction G (MultiplicativePushforward hf hq) where
  smul := act hf hq
  one_smul z := by
    change act hf hq 1 z = z
    refine ext (one_smul G z.1) fun a ha ha' => ?_
    dsimp only [act]
    rw [one_smul]
    exact eval_eq _ (by simp)
  mul_smul g h z := by
    change act hf hq (g * h) z = act hf hq g (act hf hq h z)
    refine ext (mul_smul g h z.1) fun a ha ha' => ?_
    dsimp only [act]
    rw [mul_smul]
    exact congrArg (g • ·) (congrArg (h • ·) (eval_eq _ (by simp [mul_smul])))

theorem proj_smul (g : G) (z : MultiplicativePushforward hf hq) :
    proj (g • z) = g • proj z := rfl

theorem smul_apply (g : G) (z : MultiplicativePushforward hf hq)
    (a : {a // f a = (g • z).1}) :
    ((g • z).2 a).1 = g • (z.2 ⟨g⁻¹ • a.1, by
      rw [hf, a.2]; exact inv_smul_smul g z.1⟩).1 := rfl

variable [TopologicalSpace X]

instance : TopologicalSpace (MultiplicativePushforward hf hq) :=
  inferInstanceAs (TopologicalSpace (Σ b, FiberSections f q b))

theorem continuous_proj [TopologicalSpace B] :
    Continuous (proj : MultiplicativePushforward hf hq → B) :=
  continuous_sigma fun _ => continuous_const

/-- The induced action is continuous for finite discrete `A` and discrete `B`.
Near any `g₀`, the permutations of `A` and the image of the chosen base point in `B` are fixed. -/
instance continuousSMul [TopologicalSpace G] [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul G A] [ContinuousSMul G B]
    [ContinuousSMul G X] : ContinuousSMul G (MultiplicativePushforward hf hq) := by
  refine ⟨continuous_iff_continuousAt.2 ?_⟩
  rintro ⟨g₀, b, u⟩
  have emb : IsOpenEmbedding (fun z : G × FiberSections f q b =>
      (z.1, (⟨b, z.2⟩ : MultiplicativePushforward hf hq))) :=
    IsOpenEmbedding.id.prodMap IsOpenEmbedding.sigmaMk
  refine (emb.continuousAt_iff (x := (g₀, u))).mp ?_
  let W : Set (G × FiberSections f q b) :=
    {z | z.1 • b = g₀ • b} ∩ ⋂ a : A, {z | z.1 • a = g₀ • a}
  have hW : IsOpen W :=
    ((isOpen_discrete {g₀ • b}).preimage (continuous_fst.smul continuous_const)).inter
      (isOpen_iInter_of_finite fun a =>
        (isOpen_discrete {g₀ • a}).preimage (continuous_fst.smul continuous_const))
  refine ContinuousOn.continuousAt ?_ (hW.mem_nhds (show (g₀, u) ∈ W from
    ⟨rfl, mem_iInter.mpr fun _ => rfl⟩))
  rw [continuousOn_iff_continuous_domRestrict]
  let i (a : {a // f a = g₀ • b}) : {a // f a = b} :=
    ⟨g₀⁻¹ • a.1, by rw [hf, a.2, inv_smul_smul]⟩
  have hi (z : W) (a : {a // f a = g₀ • b}) : z.1.1 • (i a).1 = a.1 :=
    (show z.1.1 • (i a).1 = g₀ • (i a).1 from mem_iInter.mp z.2.2 (i a).1).trans
      (smul_inv_smul g₀ a.1)
  let v (z : W) : FiberSections f q (g₀ • b) := fun a =>
    ⟨z.1.1 • (z.1.2 (i a)).1, by rw [hq, (z.1.2 (i a)).2, hi]⟩
  have hv : Continuous v := continuous_pi fun a =>
    ((continuous_fst.comp continuous_subtype_val).smul (continuous_subtype_val.comp
      ((continuous_apply (i a)).comp (continuous_snd.comp continuous_subtype_val)))).subtype_mk _
  have hc : Continuous (fun z : W => (⟨g₀ • b, v z⟩ : MultiplicativePushforward hf hq)) :=
    continuous_sigmaMk.comp hv
  refine hc.congr fun z => ext (Eq.symm z.2.1) fun a ha ha' => ?_
  exact congrArg (z.1.1 • ·) (eval_eq z.1.2 (i := i ⟨a, ha⟩)
    (j := ⟨z.1.1⁻¹ • a, by rw [hf, ha']; exact inv_smul_smul z.1.1 b⟩)
    (eq_inv_smul_iff.mpr (hi z ⟨a, ha⟩)))

variable {D : Type*} [MulAction G D] {p : D → B}
  (hp : ∀ (g : G) (d : D), p (g • d) = g • p d)
variable (hf hq)

/-! ### Pullback over a discrete base -/

/-- The product family obtained by pulling the pushforward back to `D`. -/
abbrev Pullback :=
  fiberProduct (proj (hf := hf) (hq := hq)) p proj_smul hp

/-- Decompose the pullback into its fibres over the points of `D`. -/
def pullbackEquiv : (Σ d, FiberSections f q (p d)) ≃ Pullback hf hq hp where
  toFun z := ⟨(⟨p z.1, z.2⟩, z.1), rfl⟩
  invFun w := ⟨w.1.2, fun a => w.1.1.2 ⟨a.1, a.2.trans (Eq.symm w.2)⟩⟩
  left_inv _ := rfl
  right_inv w := Subtype.ext (Prod.ext (ext (Eq.symm w.2) (fun _ _ _ => rfl)) rfl)

variable [TopologicalSpace D] [DiscreteTopology D]

/-- The disjoint union of the fibres over `D` has the pullback topology when `D` is discrete. -/
def pullbackHomeomorph : (Σ d, FiberSections f q (p d)) ≃ₜ Pullback hf hq hp :=
  (pullbackEquiv hf hq hp).toHomeomorphOfContinuousOpen
    (continuous_sigma fun _ => (continuous_sigmaMk.prodMk continuous_const).subtype_mk _) (by
      refine isOpenMap_sigma.mpr fun d s hs => ?_
      have he : (fun a => pullbackEquiv hf hq hp ⟨d, a⟩) '' s =
          Subtype.val ⁻¹' ((Sigma.mk (p d) '' s) ×ˢ ({d} : Set D)) := by
        ext z
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨⟨a, ha, rfl⟩, rfl⟩
        · rintro ⟨⟨a, ha, he⟩, hd⟩
          exact ⟨a, ha, Subtype.ext (Prod.ext he (Eq.symm hd))⟩
      rw [he]
      have ho : IsOpen (Sigma.mk (p d) '' s : Set (MultiplicativePushforward hf hq)) :=
        isOpenMap_sigmaMk _ hs
      exact (ho.prod (isOpen_discrete {d})).preimage continuous_subtype_val)

end MultiplicativePushforward

variable {D : Type*} [MulAction G D] {p : D → B}
  (hp : ∀ (g : G) (d : D), p (g • d) = g • p d)

theorem fiberProductSnd_smul (g : G) (c : fiberProduct f p hf hp) :
    fiberProductSnd hf hp (g • c) = g • fiberProductSnd hf hp c := rfl

namespace MultiplicativePushforward

/-! ### Reindexing products along the pullback square -/

/-- Push the pulled-back family `X ×_A C → C` forward along `C → D`, where `C = A ×_B D`. -/
abbrev PushforwardPullback :=
  MultiplicativePushforward (fiberProductSnd_smul hf hp)
    (fiberProductSnd_smul hq (fiberProductFst_smul hf hp))

/-- Match the coordinate `a` with the coordinate `(a,d)`, carrying `x` to `(x,(a,d))`. -/
def reindexEquiv : (Σ d, FiberSections f q (p d)) ≃ PushforwardPullback hf hq hp where
  toFun z := ⟨z.1, fun c =>
    let a : {a // f a = p z.1} :=
      ⟨c.1.1.1, (show f c.1.1.1 = p c.1.1.2 from c.1.2).trans (congrArg p c.2)⟩
    ⟨⟨((z.2 a).1, c.1), (z.2 a).2⟩, rfl⟩⟩
  invFun w := ⟨w.1, fun a =>
    let c : {c // fiberProductSnd hf hp c = w.1} := ⟨⟨(a.1, w.1), a.2⟩, rfl⟩
    ⟨(w.2 c).1.1.1, (show q (w.2 c).1.1.1 = fiberProductFst hf hp (w.2 c).1.1.2 from
      (w.2 c).1.2).trans (congrArg (fiberProductFst hf hp) (w.2 c).2)⟩⟩
  left_inv _ := rfl
  right_inv w := by
    refine ext rfl fun c hc hc' => Subtype.ext (Prod.ext ?_ (Eq.symm (w.2 ⟨c, hc'⟩).2))
    have he : (⟨⟨(c.1.1, w.1), (show f c.1.1 = p c.1.2 from c.2).trans
        (congrArg p hc')⟩, rfl⟩ : {c // fiberProductSnd hf hp c = w.1}) = ⟨c, hc'⟩ :=
      Subtype.ext (Subtype.ext (Prod.ext rfl (Eq.symm hc')))
    exact congrArg (fun i => (w.2 i).1.1.1) he

variable [TopologicalSpace A] [TopologicalSpace D] [DiscreteTopology D]
  [TopologicalSpace X]

omit [TopologicalSpace A] in
private theorem continuous_sections {Y : Type*} [TopologicalSpace Y] {b : B}
    {u : Y → FiberSections f q b}
    (h : ∀ (a : {a // f a = b}), Continuous fun z => (u z a).1) : Continuous u :=
  continuous_pi fun a => (h a).subtype_mk _

omit [TopologicalSpace A] in
private theorem continuous_coord {b : B} (a : {a // f a = b}) :
    Continuous fun u : FiberSections f q b => (u a).1 :=
  continuous_subtype_val.comp (continuous_apply a)

/-- The reindexing is a homeomorphism for the product topologies on the individual fibres. -/
def reindexHomeomorph : (Σ d, FiberSections f q (p d)) ≃ₜ PushforwardPullback hf hq hp where
  toEquiv := reindexEquiv hf hq hp
  continuous_toFun := by
    refine continuous_sigma fun d => continuous_sigmaMk.comp ?_
    apply continuous_sections
    intro c
    let a : {a // f a = p d} :=
      ⟨c.1.1.1, (show f c.1.1.1 = p c.1.1.2 from c.1.2).trans (congrArg p c.2)⟩
    exact ((continuous_coord (q := q) a).prodMk
      continuous_const).subtype_mk _
  continuous_invFun := by
    refine continuous_sigma fun d => continuous_sigmaMk.comp ?_
    apply continuous_sections (f := f) (q := q) (b := p d)
    intro a
    let c : {c // fiberProductSnd hf hp c = d} := ⟨⟨(a.1, d), a.2⟩, rfl⟩
    exact continuous_fst.comp (continuous_subtype_val.comp
      (continuous_coord (q := fiberProductSnd hq (fiberProductFst_smul hf hp)) c))

/-- Base change for multiplicative pushforward, over `D`. -/
def baseChange : Pullback hf hq hp ≃ₜ PushforwardPullback hf hq hp :=
  (pullbackHomeomorph hf hq hp).symm.trans (reindexHomeomorph hf hq hp)

theorem baseChange_proj (z : Pullback hf hq hp) :
    proj (baseChange hf hq hp z) = z.1.2 := rfl

theorem baseChange_smul (g : G) (z : Pullback hf hq hp) :
    baseChange hf hq hp (g • z) = g • baseChange hf hq hp z := by
  exact ext rfl fun c _ _ => Subtype.ext (Prod.ext rfl (smul_inv_smul g c).symm)

/-- The coordinate in `X` at `(a, d)` after base change is the original coordinate at `a`. -/
theorem baseChange_apply (z : Pullback hf hq hp) (c : fiberProduct f p hf hp)
    (hc : fiberProductSnd hf hp c = (baseChange hf hq hp z).1)
    (ha : f c.1.1 = z.1.1.1) :
    ((baseChange hf hq hp z).2 ⟨c, hc⟩).1.1.1 = (z.1.1.2 ⟨c.1.1, ha⟩).1 := rfl

/-! ### Naturality -/

variable {Y : Type*} [TopologicalSpace Y] [MulAction G Y] {r : Y → A}
  (hr : ∀ (g : G) (y : Y), r (g • y) = g • r y)
  (k : EquivariantMap G X Y) (hk : ∀ x, r (k x) = q x)

/-- Multiplicative pushforward of a `G`-map over `A` acts coordinatewise. -/
def map : EquivariantMap G (MultiplicativePushforward hf hq) (MultiplicativePushforward hf hr) where
  toFun z := ⟨z.1, fun a => ⟨k (z.2 a).1, (hk _).trans (z.2 a).2⟩⟩
  continuous_toFun := by
    refine continuous_sigma fun b => continuous_sigmaMk.comp ?_
    apply continuous_sections (f := f) (q := r) (b := b)
    exact fun a => k.continuous.comp (continuous_coord (q := q) a)
  map_smul' g z := by
    exact ext rfl fun a ha _ => k.map_smul g (z.2 ⟨g⁻¹ • a, by
      rw [hf, ha]
      exact inv_smul_smul g z.1⟩).1

/-- Pull a `G`-map over `A` back along `u : D → A`. -/
def pullMap {u : D → A} (hu : ∀ (g : G) (d : D), u (g • d) = g • u d) :
    EquivariantMap G (fiberProduct q u hq hu) (fiberProduct r u hr hu) where
  toFun z := ⟨(k z.1.1, z.1.2), (hk z.1.1).trans z.2⟩
  continuous_toFun := ((k.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  map_smul' g z := Subtype.ext (Prod.ext (k.map_smul g z.1.1) rfl)

/-- The base change homeomorphism commutes with morphisms of spaces over `A`. -/
theorem baseChange_natural (z : Pullback hf hq hp) :
    baseChange hf hr hp (pullMap proj_smul proj_smul (map hf hq hr k hk) (fun _ => rfl) hp z) =
      map (fiberProductSnd_smul hf hp)
        (fiberProductSnd_smul hq (fiberProductFst_smul hf hp))
        (fiberProductSnd_smul hr (fiberProductFst_smul hf hp))
        (pullMap hq hr k hk (fiberProductFst_smul hf hp)) (fun _ => rfl)
        (baseChange hf hq hp z) := rfl

end MultiplicativePushforward
end TopComb
