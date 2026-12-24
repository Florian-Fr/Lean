module

public import TopComb.Smith.CupNaturality
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.RepresentationTheory.Basic

@[expose] public section

/-!
# Equivariant cochains on the vertex tuples of a simplicial complex

Let a group `G` act on the vertices `W` of a complex `K` with a subcomplex `L`, and let `ρ` be a
representation of `G` on an `R`-module `M`. An *equivariant tuple cochain* of degree `n` is a
function `c` on the tuples `(w₀, …, wₙ)` of vertices that span faces of `K` (repetitions allowed),
with values in `M`, such that `c (g w) = ρ(g) c(w)` and `c` vanishes on the tuples that span faces
of `L`. With the alternating sum over the faces as coboundary they form a cochain complex
`CechBorel.cochainComplex K L ρ`; its cohomology is `CechBorel.tupleCohomology K L ρ n`.

The tuples of a complex form a simplicial set `CechBorel.tupleSet K`, so that every natural
operation on cochains of simplicial sets preserves the equivariant cochains. If `G` acts freely on
`W`, the equivariant cochains are the cochains of the quotient simplicial set with coefficients in
the local system given by `M`. For `W = V × G`, where `V` are the vertices of the nerve of an
invariant covering of a `G`-space `X`, this is the model of the Borel construction `X ×_G EG` used
in `TopComb.CechBorel.Cohomology`.

* `CechBorel.Spans`, `CechBorel.Tuple`, `CechBorel.tupleSet`: tuples spanning faces.
* `CechBorel.Carries f K K'`: the map `f` on vertices sends faces of `K` into faces of `K'`.
* `CechBorel.cochains`, `CechBorel.coboundary`, `CechBorel.cochainComplex`.
* `CechBorel.cocycleClass`: the class of an equivariant cocycle; every class is of this form
  (`CechBorel.exists_cocycleClass`), and it vanishes exactly for coboundaries
  (`CechBorel.cocycleClass_eq_zero_iff`).
* `CechBorel.cochainMap`: the map of a homomorphism `α : H → G`, a map `f` of vertices equivariant
  along `α`, and an equivariant map `φ` of coefficients: `c ↦ φ ∘ c ∘ f`; functorial
  (`CechBorel.cochainMap_comp`, `CechBorel.cochainMap_id`).
* `CechBorel.tupleCohomologyMap`: the induced map in cohomology.
-/

noncomputable section

open CategoryTheory Finset Finsupp TopComb.Smith
open scoped Simplicial

namespace TopComb.CechBorel

universe u v

section Tuples

variable {W W' : Type u}

/-- **Tuples spanning a face**: all entries of `w` lie in one face of `K`. -/
def Spans (K : PreAbstractSimplicialComplex W) {n : ℕ} (w : Fin n → W) : Prop :=
  ∃ s ∈ K, ∀ i, w i ∈ s

theorem Spans.comp {K : PreAbstractSimplicialComplex W} {n m : ℕ} {w : Fin n → W}
    (h : Spans K w) (e : Fin m → Fin n) : Spans K (w ∘ e) :=
  let ⟨s, hs, hw⟩ := h
  ⟨s, hs, fun i => hw (e i)⟩

theorem Spans.mono {K L : PreAbstractSimplicialComplex W} (hKL : K ≤ L) {n : ℕ} {w : Fin n → W}
    (h : Spans K w) : Spans L w :=
  let ⟨s, hs, hw⟩ := h
  ⟨s, hKL hs, hw⟩

/-- A nonempty tuple spans a face exactly when the set of its entries is a face. -/
theorem spans_iff_image_mem [DecidableEq W] {K : PreAbstractSimplicialComplex W} {n : ℕ}
    {w : Fin (n + 1) → W} : Spans K w ↔ univ.image w ∈ K := by
  refine ⟨fun ⟨s, hs, hw⟩ => ?_, fun h => ⟨_, h, fun i => mem_image_of_mem w (mem_univ i)⟩⟩
  refine K.isRelLowerSet_faces.mem_of_le hs (fun x hx => ?_) (univ_nonempty.image w)
  obtain ⟨i, -, rfl⟩ := mem_image.mp hx
  exact hw i

/-- **The map `f` carries `K` into `K'`**: it sends the vertices of every face of `K` into a face
of `K'`. -/
def Carries (f : W → W') (K : PreAbstractSimplicialComplex W)
    (K' : PreAbstractSimplicialComplex W') : Prop :=
  ∀ ⦃s : Finset W⦄, s ∈ K → ∃ t ∈ K', ∀ w ∈ s, f w ∈ t

theorem Carries.spans {f : W → W'} {K : PreAbstractSimplicialComplex W}
    {K' : PreAbstractSimplicialComplex W'} (hf : Carries f K K') {n : ℕ} {w : Fin n → W}
    (h : Spans K w) : Spans K' (f ∘ w) :=
  let ⟨_, hs, hw⟩ := h
  let ⟨t, ht, hst⟩ := hf hs
  ⟨t, ht, fun i => hst _ (hw i)⟩

theorem Carries.comp {W'' : Type u} {f : W → W'} {f' : W' → W''}
    {K : PreAbstractSimplicialComplex W} {K' : PreAbstractSimplicialComplex W'}
    {K'' : PreAbstractSimplicialComplex W''} (hf' : Carries f' K' K'') (hf : Carries f K K') :
    Carries (f' ∘ f) K K'' := fun _ hs =>
  let ⟨_, ht, hst⟩ := hf hs
  let ⟨r, hr, htr⟩ := hf' ht
  ⟨r, hr, fun w hw => htr _ (hst w hw)⟩

theorem Carries.id_of_le {K L : PreAbstractSimplicialComplex W} (h : K ≤ L) : Carries id K L :=
  fun s hs => ⟨s, h hs, fun _ hw => hw⟩

/-- **Tuples of vertices of `K`**: the tuples `(w₀, …, wₙ)` spanning a face. -/
abbrev Tuple (K : PreAbstractSimplicialComplex W) (n : ℕ) : Type u :=
  {w : Fin (n + 1) → W // Spans K w}

/-- The tuple of the entries `w (e 0), …, w (e m)`. -/
def Tuple.comp {K : PreAbstractSimplicialComplex W} {n m : ℕ} (w : Tuple K n)
    (e : Fin (m + 1) → Fin (n + 1)) : Tuple K m :=
  ⟨w.1 ∘ e, w.2.comp e⟩

/-- **The simplicial set of vertex tuples** of a complex: its `n`-simplices are the tuples
`(w₀, …, wₙ)` spanning a face of `K`, with repetition of entries as degeneracies. -/
def tupleSet (K : PreAbstractSimplicialComplex W) : SSet.{u} where
  obj n := Tuple K n.unop.len
  map f := ↾fun w => Tuple.comp w f.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map of simplicial sets of a map of vertices that carries `K` into `K'`. -/
def tupleSetMap {K : PreAbstractSimplicialComplex W} {K' : PreAbstractSimplicialComplex W'}
    (f : W → W') (hf : Carries f K K') : tupleSet K ⟶ tupleSet K' where
  app n := ↾fun w : Tuple K n.unop.len => (⟨f ∘ w.1, hf.spans w.2⟩ : Tuple K' n.unop.len)
  naturality _ _ _ := rfl

end Tuples

section Cochains

variable {W : Type u} {G : Type} [Group G] [MulAction G W] {R : Type v} [CommRing R]
  {M : ModuleCat.{max u v} R}

variable (K L : PreAbstractSimplicialComplex W) (ρ : Representation R G M)

/-- **Equivariant tuple cochains** of the pair `(K, L)`: functions `c` on the tuples of `K` with
`c (g w) = ρ(g) c(w)` that vanish on the tuples of `L`. -/
def cochains (n : ℕ) : Submodule R (Tuple K n → M) where
  carrier := {c | (∀ (g : G) (x y : Tuple K n), y.1 = g • x.1 → c y = ρ g (c x)) ∧
    ∀ x : Tuple K n, Spans L x.1 → c x = 0}
  add_mem' {a b} ha hb := ⟨fun g x y h => by
    rw [Pi.add_apply, Pi.add_apply, ha.1 g x y h, hb.1 g x y h, map_add], fun x hx => by
    rw [Pi.add_apply, ha.2 x hx, hb.2 x hx, add_zero]⟩
  zero_mem' := ⟨fun g x y _ => by rw [Pi.zero_apply, Pi.zero_apply, map_zero], fun _ _ => rfl⟩
  smul_mem' r a ha := ⟨fun g x y h => by
    rw [Pi.smul_apply, Pi.smul_apply, ha.1 g x y h, map_smul], fun x hx => by
    rw [Pi.smul_apply, ha.2 x hx, smul_zero]⟩

variable {K L ρ}

/-- Equivariance of a cochain. -/
theorem cochains_smul {n : ℕ} (c : cochains K L ρ n) (g : G) {x y : Tuple K n}
    (h : y.1 = g • x.1) : c.1 y = ρ g (c.1 x) :=
  c.2.1 g x y h

/-- A cochain vanishes on the tuples of `L`. -/
theorem cochains_eq_zero {n : ℕ} (c : cochains K L ρ n) {x : Tuple K n} (h : Spans L x.1) :
    c.1 x = 0 :=
  c.2.2 x h

variable (K L ρ)

/-- **The coboundary**: `(δc)(w₀, …, w_{n+1}) = Σⱼ (−1)ʲ c(w₀, …, ŵⱼ, …, w_{n+1})`. -/
def coboundary (n : ℕ) : cochains K L ρ n →ₗ[R] cochains K L ρ (n + 1) where
  toFun c := ⟨fun w => ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) • c.1 (w.comp j.succAbove),
    fun g x y h => by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, cochains_smul c g (x := x.comp j.succAbove)]
      exact congrArg (· ∘ j.succAbove) h,
    fun x hx => Finset.sum_eq_zero fun j _ => by
      rw [cochains_eq_zero c (x := x.comp j.succAbove) (hx.comp _), smul_zero]⟩
  map_add' a b := Subtype.ext <| funext fun w => by
    simp only [Submodule.coe_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r a := Subtype.ext <| funext fun w => by
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

variable {K L ρ}

theorem coboundary_apply {n : ℕ} (c : cochains K L ρ n) (w : Tuple K (n + 1)) :
    (coboundary K L ρ n c).1 w =
      ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) • c.1 (w.comp j.succAbove) :=
  rfl

open Classical in
/-- **The value of a cochain on any tuple**, zero on the tuples that span no face of `K`. -/
def value {n : ℕ} (c : cochains K L ρ n) (w : Fin (n + 1) → W) : M :=
  if h : Spans K w then c.1 ⟨w, h⟩ else 0

theorem value_of_spans {n : ℕ} (c : cochains K L ρ n) {w : Fin (n + 1) → W} (h : Spans K w) :
    value c w = c.1 ⟨w, h⟩ :=
  dite_eq_left h

theorem value_eq_zero {n : ℕ} (c : cochains K L ρ n) {w : Fin (n + 1) → W} (h : Spans L w) :
    value c w = 0 := by
  by_cases hK : Spans K w
  · rw [value_of_spans c hK, cochains_eq_zero c h]
  · exact dite_eq_right hK

/-- **Evaluation of a cochain on tuple chains**, linear in the chain. -/
def evalChain {n : ℕ} (c : cochains K L ρ n) : TupleChain W R n →ₗ[R] M :=
  linearCombination R (value c)

theorem evalChain_single {n : ℕ} (c : cochains K L ρ n) (w : Fin (n + 1) → W) :
    evalChain c (single w 1) = value c w := by
  rw [evalChain, linearCombination_single, one_smul]

/-- The coboundary is evaluation on the boundary. -/
theorem evalChain_tupleBoundary_single {n : ℕ} (c : cochains K L ρ n) {w : Fin (n + 2) → W}
    (h : Spans K w) :
    evalChain c (tupleBoundary R n (single w 1)) = value (coboundary K L ρ n c) w := by
  rw [tupleBoundary_single, map_sum, value_of_spans _ h, coboundary_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, evalChain_single, value_of_spans c (h.comp _)]
  rfl

theorem coboundary_coboundary {n : ℕ} (c : cochains K L ρ n) :
    coboundary K L ρ (n + 1) (coboundary K L ρ n c) = 0 := by
  refine Subtype.ext (funext fun w => ?_)
  rw [← value_of_spans _ w.2, ← evalChain_tupleBoundary_single _ w.2, tupleBoundary_single, map_sum]
  have h : ∀ j : Fin (n + 3), evalChain (coboundary K L ρ n c)
      ((-1 : R) ^ (j : ℕ) • single (w.1 ∘ j.succAbove) 1) =
        evalChain c (tupleBoundary R n ((-1 : R) ^ (j : ℕ) • single (w.1 ∘ j.succAbove) 1)) := by
    intro j
    rw [map_smul, map_smul, map_smul, evalChain_single,
      evalChain_tupleBoundary_single c (w.2.comp _)]
  rw [Finset.sum_congr rfl fun j _ => h j, ← map_sum, ← map_sum, ← tupleBoundary_single,
    tupleBoundary_tupleBoundary, map_zero]
  rfl

variable (K L ρ)

/-- **The complex of equivariant tuple cochains** of the pair `(K, L)` with coefficients in the
representation `ρ`. -/
def cochainComplex : CochainComplex (ModuleCat.{max u v} R) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of R (cochains K L ρ n))
    (fun n => ModuleCat.ofHom (coboundary K L ρ n)) fun n => by
      refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
      exact coboundary_coboundary c

theorem cochainComplex_d (n : ℕ) :
    (cochainComplex K L ρ).d n (n + 1) = ModuleCat.ofHom (coboundary K L ρ n) := by
  have := CochainComplex.of_d (fun n => ModuleCat.of R (cochains K L ρ n))
    (fun n => ModuleCat.ofHom (coboundary K L ρ n)) n
  exact this

/-- **Equivariant tuple cohomology** of the pair `(K, L)` with coefficients in `ρ`. -/
abbrev tupleCohomology (n : ℕ) : ModuleCat.{max u v} R :=
  (cochainComplex K L ρ).homology n

/-- **Equivariant tuple cocycles.** -/
def cocycles (n : ℕ) : Submodule R (cochains K L ρ n) :=
  LinearMap.ker (coboundary K L ρ n)

variable {K L ρ}

theorem mem_cocycles {n : ℕ} {c : cochains K L ρ n} :
    c ∈ cocycles K L ρ n ↔ coboundary K L ρ n c = 0 :=
  LinearMap.mem_ker

theorem cochainComplex_d_apply {n : ℕ} (c : cochains K L ρ n) :
    ((cochainComplex K L ρ).d n (n + 1)).hom c = coboundary K L ρ n c := by
  rw [cochainComplex_d]
  rfl

theorem next_nat (n : ℕ) : (ComplexShape.up ℕ).next n = n + 1 :=
  (ComplexShape.up ℕ).next_eq' rfl

variable (K L ρ) in
/-- The cocycles as the kernel of the differential of the cochain complex. -/
def cocyclesToKer (n : ℕ) :
    cocycles K L ρ n →ₗ[R] LinearMap.ker ((cochainComplex K L ρ).d n (n + 1)).hom where
  toFun c := ⟨c.1, (cochainComplex_d_apply c.1).trans (mem_cocycles.1 c.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (K L ρ) in
/-- **The class of a cocycle.** -/
def cocycleClass (n : ℕ) : cocycles K L ρ n →ₗ[R] tupleCohomology K L ρ n :=
  (cochainComplex K L ρ).moduleCatKerHomologyClass (next_nat n) ∘ₗ cocyclesToKer K L ρ n

theorem cocycleClass_apply {n : ℕ} (c : cocycles K L ρ n) :
    cocycleClass K L ρ n c =
      (cochainComplex K L ρ).moduleCatKerHomologyClass (next_nat n) (cocyclesToKer K L ρ n c) :=
  rfl

/-- The class of a cocycle as the class of a cycle of the cochain complex. -/
theorem homologyπ_moduleCatCyclesMk {n : ℕ} (c : cocycles K L ρ n)
    (hc : (cochainComplex K L ρ).d n (n + 1) c.1 = 0) :
    (cochainComplex K L ρ).homologyπ n
      ((cochainComplex K L ρ).moduleCatCyclesMk c.1 (n + 1) (next_nat n) hc) =
        cocycleClass K L ρ n c := by
  rw [cocycleClass_apply,
    ← (cochainComplex K L ρ).moduleCatKerHomologyClass_moduleCatCyclesToKer (next_nat n)]
  refine congrArg _ (Subtype.ext ?_)
  exact (HomologicalComplex.coe_moduleCatCyclesToKer _ _ _ _).trans
    (HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _)

/-- **Every class is the class of a cocycle.** -/
theorem exists_cocycleClass {n : ℕ} (x : tupleCohomology K L ρ n) :
    ∃ c : cocycles K L ρ n, cocycleClass K L ρ n c = x := by
  obtain ⟨z, hz⟩ := (cochainComplex K L ρ).moduleCatKerHomologyClass_surjective (next_nat n) x
  exact ⟨⟨z.1, mem_cocycles.2 ((cochainComplex_d_apply z.1).symm.trans z.2)⟩, hz⟩

theorem cocycleClass_surjective {n : ℕ} : Function.Surjective (cocycleClass K L ρ n) :=
  exists_cocycleClass

/-- **A cocycle of positive degree has class zero exactly when it is a coboundary.** -/
theorem cocycleClass_succ_eq_zero_iff {n : ℕ} (c : cocycles K L ρ (n + 1)) :
    cocycleClass K L ρ (n + 1) c = 0 ↔ ∃ b : cochains K L ρ n, coboundary K L ρ n b = c.1 := by
  rw [cocycleClass_apply, (cochainComplex K L ρ).exact_inclusion_moduleCatKerHomologyClass
    (next_nat (n + 1)) (CochainComplex.prev_nat_succ n)]
  constructor
  · rintro ⟨⟨_, b, rfl⟩, h⟩
    exact ⟨b, (cochainComplex_d_apply b).symm.trans (congrArg Subtype.val h)⟩
  · rintro ⟨b, h⟩
    exact ⟨⟨_, b, rfl⟩, Subtype.ext ((cochainComplex_d_apply b).trans h)⟩

/-- **A cocycle of degree zero has class zero only if it is zero.** -/
theorem cocycleClass_zero_injective : Function.Injective (cocycleClass K L ρ 0) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  rw [cocycleClass_apply, (cochainComplex K L ρ).exact_inclusion_moduleCatKerHomologyClass
    (next_nat 0) CochainComplex.prev_nat_zero] at hc
  obtain ⟨⟨_, b, rfl⟩, h⟩ := hc
  have h' : ((cochainComplex K L ρ).d 0 0).hom b = c.1 := congrArg Subtype.val h
  rw [(cochainComplex K L ρ).shape 0 0 (by simp)] at h'
  exact Subtype.ext h'.symm

/-- Two cocycles have the same class if they differ by a coboundary. -/
theorem cocycleClass_eq_of_sub {n : ℕ} {a b : cocycles K L ρ (n + 1)} (e : cochains K L ρ n)
    (h : a.1 - b.1 = coboundary K L ρ n e) :
    cocycleClass K L ρ (n + 1) a = cocycleClass K L ρ (n + 1) b := by
  rw [← sub_eq_zero, ← map_sub, cocycleClass_succ_eq_zero_iff]
  exact ⟨e, h.symm⟩

end Cochains

section Maps

variable {W₁ W₂ W₃ : Type u} {G₁ G₂ G₃ : Type} [Group G₁] [Group G₂] [Group G₃]
  [MulAction G₁ W₁] [MulAction G₂ W₂] [MulAction G₃ W₃] {R : Type v} [CommRing R]
  {M₁ M₂ M₃ : ModuleCat.{max u v} R} {ρ₁ : Representation R G₁ M₁} {ρ₂ : Representation R G₂ M₂}
  {ρ₃ : Representation R G₃ M₃}
  {K₁ L₁ : PreAbstractSimplicialComplex W₁} {K₂ L₂ : PreAbstractSimplicialComplex W₂}
  {K₃ L₃ : PreAbstractSimplicialComplex W₃}

/-- **The map of cochains** `c ↦ φ ∘ c ∘ f` of a homomorphism `α`, a map `f` of vertices
equivariant along `α` and an equivariant map `φ` of coefficients, in degree `n`. -/
def cochainsMap (α : G₁ →* G₂) (f : W₁ → W₂) (hf : ∀ g w, f (g • w) = α g • f w)
    (hK : Carries f K₁ K₂) (hL : Carries f L₁ L₂) (φ : M₂ →ₗ[R] M₁)
    (hφ : ∀ g m, φ (ρ₂ (α g) m) = ρ₁ g (φ m)) (n : ℕ) :
    cochains K₂ L₂ ρ₂ n →ₗ[R] cochains K₁ L₁ ρ₁ n where
  toFun c := ⟨fun w => φ (c.1 ⟨f ∘ w.1, hK.spans w.2⟩),
    fun g x _ h => (congrArg φ (cochains_smul c (α g) (x := ⟨f ∘ x.1, hK.spans x.2⟩)
      (funext fun i => (congrArg f (congrFun h i)).trans (hf g (x.1 i))))).trans (hφ g _),
    fun _ hx => (congrArg φ (cochains_eq_zero c (hL.spans hx))).trans (map_zero φ)⟩
  map_add' _ _ := Subtype.ext <| funext fun _ => map_add φ _ _
  map_smul' _ _ := Subtype.ext <| funext fun _ => map_smul φ _ _

theorem coboundary_cochainsMap (α : G₁ →* G₂) (f : W₁ → W₂) (hf : ∀ g w, f (g • w) = α g • f w)
    (hK : Carries f K₁ K₂) (hL : Carries f L₁ L₂) (φ : M₂ →ₗ[R] M₁)
    (hφ : ∀ g m, φ (ρ₂ (α g) m) = ρ₁ g (φ m)) (n : ℕ) (c : cochains K₂ L₂ ρ₂ n) :
    coboundary K₁ L₁ ρ₁ n (cochainsMap α f hf hK hL φ hφ n c) =
      cochainsMap α f hf hK hL φ hφ (n + 1) (coboundary K₂ L₂ ρ₂ n c) :=
  Subtype.ext <| funext fun w => Eq.symm <|
    (map_sum φ (fun j : Fin (n + 2) => (-1 : R) ^ (j : ℕ) •
      c.1 (Tuple.comp ⟨f ∘ w.1, hK.spans w.2⟩ j.succAbove)) univ).trans <|
      Finset.sum_congr rfl fun _ _ => map_smul φ _ _

/-- **The cochain map** `c ↦ φ ∘ c ∘ f` of a homomorphism `α : G₁ → G₂`, a map `f` of vertices
equivariant along `α` that carries `(K₁, L₁)` into `(K₂, L₂)`, and a linear map `φ` of
coefficients with `φ (ρ₂(α g) m) = ρ₁(g) φ(m)`. -/
def cochainMap (α : G₁ →* G₂) (f : W₁ → W₂) (hf : ∀ g w, f (g • w) = α g • f w)
    (hK : Carries f K₁ K₂) (hL : Carries f L₁ L₂) (φ : M₂ →ₗ[R] M₁)
    (hφ : ∀ g m, φ (ρ₂ (α g) m) = ρ₁ g (φ m)) :
    cochainComplex K₂ L₂ ρ₂ ⟶ cochainComplex K₁ L₁ ρ₁ :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (cochainsMap α f hf hK hL φ hφ n)) fun n => by
    refine ModuleCat.hom_ext (LinearMap.ext fun (c : cochains K₂ L₂ ρ₂ n) => ?_)
    rw [cochainComplex_d, cochainComplex_d]
    exact coboundary_cochainsMap α f hf hK hL φ hφ n c

theorem cochainMap_f_apply (α : G₁ →* G₂) (f : W₁ → W₂) (hf : ∀ g w, f (g • w) = α g • f w)
    (hK : Carries f K₁ K₂) (hL : Carries f L₁ L₂) (φ : M₂ →ₗ[R] M₁)
    (hφ : ∀ g m, φ (ρ₂ (α g) m) = ρ₁ g (φ m)) (n : ℕ) (c : cochains K₂ L₂ ρ₂ n) :
    ((cochainMap α f hf hK hL φ hφ).f n).hom c = cochainsMap α f hf hK hL φ hφ n c :=
  rfl

/-- **The induced map in equivariant tuple cohomology.** -/
def tupleCohomologyMap (α : G₁ →* G₂) (f : W₁ → W₂) (hf : ∀ g w, f (g • w) = α g • f w)
    (hK : Carries f K₁ K₂) (hL : Carries f L₁ L₂) (φ : M₂ →ₗ[R] M₁)
    (hφ : ∀ g m, φ (ρ₂ (α g) m) = ρ₁ g (φ m)) (n : ℕ) :
    tupleCohomology K₂ L₂ ρ₂ n ⟶ tupleCohomology K₁ L₁ ρ₁ n :=
  HomologicalComplex.homologyMap (cochainMap α f hf hK hL φ hφ) n

/-- The induced map on cocycles. -/
def cocyclesMap (α : G₁ →* G₂) (f : W₁ → W₂) (hf : ∀ g w, f (g • w) = α g • f w)
    (hK : Carries f K₁ K₂) (hL : Carries f L₁ L₂) (φ : M₂ →ₗ[R] M₁)
    (hφ : ∀ g m, φ (ρ₂ (α g) m) = ρ₁ g (φ m)) (n : ℕ) :
    cocycles K₂ L₂ ρ₂ n →ₗ[R] cocycles K₁ L₁ ρ₁ n :=
  (cochainsMap α f hf hK hL φ hφ n).restrict fun c hc => by
    rw [mem_cocycles] at hc ⊢
    refine (coboundary_cochainsMap α f hf hK hL φ hφ n c).trans ?_
    rw [hc, map_zero]

/-- **The induced map on classes of cocycles.** -/
theorem tupleCohomologyMap_cocycleClass (α : G₁ →* G₂) (f : W₁ → W₂)
    (hf : ∀ g w, f (g • w) = α g • f w) (hK : Carries f K₁ K₂) (hL : Carries f L₁ L₂)
    (φ : M₂ →ₗ[R] M₁) (hφ : ∀ g m, φ (ρ₂ (α g) m) = ρ₁ g (φ m)) (n : ℕ)
    (c : cocycles K₂ L₂ ρ₂ n) :
    (tupleCohomologyMap α f hf hK hL φ hφ n).hom (cocycleClass K₂ L₂ ρ₂ n c) =
      cocycleClass K₁ L₁ ρ₁ n (cocyclesMap α f hf hK hL φ hφ n c) :=
  HomologicalComplex.homologyMap_moduleCatKerHomologyClass (next_nat n)
    (cochainMap α f hf hK hL φ hφ) (cocyclesToKer K₂ L₂ ρ₂ n c)

/-- **Functoriality of the cochain maps**: composites. -/
theorem cochainMap_comp (α : G₁ →* G₂) (f : W₁ → W₂) (hf : ∀ g w, f (g • w) = α g • f w)
    (hK : Carries f K₁ K₂) (hL : Carries f L₁ L₂) (φ : M₂ →ₗ[R] M₁)
    (hφ : ∀ g m, φ (ρ₂ (α g) m) = ρ₁ g (φ m))
    (β : G₂ →* G₃) (f' : W₂ → W₃) (hf' : ∀ g w, f' (g • w) = β g • f' w)
    (hK' : Carries f' K₂ K₃) (hL' : Carries f' L₂ L₃) (ψ : M₃ →ₗ[R] M₂)
    (hψ : ∀ g m, ψ (ρ₃ (β g) m) = ρ₂ g (ψ m)) :
    cochainMap β f' hf' hK' hL' ψ hψ ≫ cochainMap α f hf hK hL φ hφ =
      cochainMap (β.comp α) (f' ∘ f)
        (fun g w => (congrArg f' (hf g w)).trans (hf' (α g) (f w))) (hK'.comp hK) (hL'.comp hL)
        (φ ∘ₗ ψ) (fun g m => (congrArg φ (hψ (α g) m)).trans (hφ g (ψ m))) :=
  HomologicalComplex.hom_ext _ _ fun _ => rfl

/-- **Functoriality of the cochain maps**: a map given by identities is the identity. -/
theorem cochainMap_id (hf : ∀ (g : G₁) (w : W₁), id (g • w) = MonoidHom.id G₁ g • id w)
    (hK : Carries id K₁ K₁) (hL : Carries id L₁ L₁)
    (hφ : ∀ g m, LinearMap.id (ρ₁ (MonoidHom.id G₁ g) m) = ρ₁ g (LinearMap.id m)) :
    cochainMap (MonoidHom.id G₁) id hf hK hL LinearMap.id hφ = 𝟙 (cochainComplex K₁ L₁ ρ₁) :=
  HomologicalComplex.hom_ext _ _ fun _ => rfl

/-- **Functoriality in cohomology**: composites. -/
theorem tupleCohomologyMap_comp (α : G₁ →* G₂) (f : W₁ → W₂)
    (hf : ∀ g w, f (g • w) = α g • f w) (hK : Carries f K₁ K₂) (hL : Carries f L₁ L₂)
    (φ : M₂ →ₗ[R] M₁) (hφ : ∀ g m, φ (ρ₂ (α g) m) = ρ₁ g (φ m))
    (β : G₂ →* G₃) (f' : W₂ → W₃) (hf' : ∀ g w, f' (g • w) = β g • f' w)
    (hK' : Carries f' K₂ K₃) (hL' : Carries f' L₂ L₃) (ψ : M₃ →ₗ[R] M₂)
    (hψ : ∀ g m, ψ (ρ₃ (β g) m) = ρ₂ g (ψ m)) (n : ℕ) :
    tupleCohomologyMap β f' hf' hK' hL' ψ hψ n ≫ tupleCohomologyMap α f hf hK hL φ hφ n =
      tupleCohomologyMap (β.comp α) (f' ∘ f)
        (fun g w => (congrArg f' (hf g w)).trans (hf' (α g) (f w))) (hK'.comp hK) (hL'.comp hL)
        (φ ∘ₗ ψ) (fun g m => (congrArg φ (hψ (α g) m)).trans (hφ g (ψ m))) n := by
  refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans ?_
  rw [cochainMap_comp]
  rfl

/-- **Functoriality in cohomology**: a map given by identities is the identity. -/
theorem tupleCohomologyMap_id (hf : ∀ (g : G₁) (w : W₁), id (g • w) = MonoidHom.id G₁ g • id w)
    (hK : Carries id K₁ K₁) (hL : Carries id L₁ L₁)
    (hφ : ∀ g m, LinearMap.id (ρ₁ (MonoidHom.id G₁ g) m) = ρ₁ g (LinearMap.id m)) (n : ℕ) :
    tupleCohomologyMap (MonoidHom.id G₁) id hf hK hL LinearMap.id hφ n =
      𝟙 (tupleCohomology K₁ L₁ ρ₁ n) := by
  rw [tupleCohomologyMap, cochainMap_id, HomologicalComplex.homologyMap_id]

end Maps

end TopComb.CechBorel
