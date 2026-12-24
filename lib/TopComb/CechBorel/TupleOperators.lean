module

public import TopComb.CechBorel.TupleCochains

@[expose] public section

/-!
# Natural operators on tuple chains and the independence of vertex maps

Let `G₁`, `G₂` act on the vertices `W₁`, `W₂` of the pairs of complexes `(K₁, L₁)` and
`(K₂, L₂)`, and let `α : G₁ → G₂` be a homomorphism. A `CechBorel.TupleOperator` of degree
`(n, m)` is a linear map from `n`-tuple chains to `m`-tuple chains that is equivariant along `α`
and carries the tuples of each face of `K₁` (of `L₁`) into the chains on a face of `K₂` (of `L₂`).
It acts on equivariant cochains by evaluation (`CechBorel.TupleOperator.pull`).

Two families `F`, `G` of operators that commute with the boundary, agree on the augmentation and
have a common carrier are joined by an equivariant chain homotopy, given by the cone recursion
`D[v₀, …, vₙ] = f(v₀) · (G v − F v − D(∂v))`. So they have the same effect in cohomology
(`CechBorel.cocycleClass_pull_eq`). In particular two equivariant maps of vertices that are
*contiguous* (`CechBorel.Contiguous`: the images of each face lie together in one face) induce the
same map in equivariant tuple cohomology (`CechBorel.tupleCohomologyMap_eq_of_contiguous`).
-/

noncomputable section

open CategoryTheory Finset Finsupp TopComb.Smith

namespace TopComb.CechBorel

universe u v

section Chains

variable {W₁ W₂ W₃ : Type u} (R : Type v) [CommRing R]

/-- **The map of tuple chains** of a map of vertices. -/
def chainMap (f : W₁ → W₂) (n : ℕ) : TupleChain W₁ R n →ₗ[R] TupleChain W₂ R n :=
  lmapDomain R R fun v => f ∘ v

theorem chainMap_single (f : W₁ → W₂) {n : ℕ} (v : Fin (n + 1) → W₁) (r : R) :
    chainMap R f n (single v r) = single (f ∘ v) r :=
  mapDomain_single

theorem chainMap_chainMap (f' : W₂ → W₃) (f : W₁ → W₂) {n : ℕ} (z : TupleChain W₁ R n) :
    chainMap R f' n (chainMap R f n z) = chainMap R (f' ∘ f) n z :=
  mapDomain_comp.symm

theorem tupleBoundary_chainMap (f : W₁ → W₂) {n : ℕ} (z : TupleChain W₁ R (n + 1)) :
    tupleBoundary R n (chainMap R f (n + 1) z) = chainMap R f n (tupleBoundary R n z) := by
  refine LinearMap.congr_fun (f := tupleBoundary R n ∘ₗ chainMap R f (n + 1))
    (g := chainMap R f n ∘ₗ tupleBoundary R n) (lhom_ext' fun v => LinearMap.ext_ring ?_) z
  change tupleBoundary R n (chainMap R f (n + 1) (single v 1)) =
    chainMap R f n (tupleBoundary R n (single v 1))
  rw [chainMap_single, tupleBoundary_single, tupleBoundary_single, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, chainMap_single]
  rfl

theorem chainMap_tupleCone (f : W₁ → W₂) (x : W₁) {n : ℕ} (z : TupleChain W₁ R n) :
    chainMap R f (n + 1) (tupleCone R x n z) = tupleCone R (f x) n (chainMap R f n z) := by
  refine LinearMap.congr_fun (f := chainMap R f (n + 1) ∘ₗ tupleCone R x n)
    (g := tupleCone R (f x) n ∘ₗ chainMap R f n) (lhom_ext' fun v => LinearMap.ext_ring ?_) z
  change chainMap R f (n + 1) (tupleCone R x n (single v 1)) =
    tupleCone R (f x) n (chainMap R f n (single v 1))
  rw [tupleCone_single, chainMap_single, chainMap_single, tupleCone_single]
  congr 1
  funext i
  refine Fin.cases rfl (fun i => rfl) i

/-- **The augmentation** of the vertex chains: the sum of the coefficients. -/
def augmentation (W : Type u) : TupleChain W R 0 →ₗ[R] R :=
  linearCombination R fun _ => 1

theorem augmentation_single {W : Type u} (v : Fin 1 → W) (r : R) :
    augmentation R W (single v r) = r := by
  rw [augmentation, linearCombination_single, smul_eq_mul, mul_one]

/-- The cone on a chain of vertices: `∂(x · z) = z − ε(z) x`. -/
theorem tupleBoundary_tupleCone_zero {W : Type u} (x : W) (z : TupleChain W R 0) :
    tupleBoundary R 0 (tupleCone R x 0 z) = z - single (fun _ => x) (augmentation R W z) := by
  refine LinearMap.congr_fun (f := tupleBoundary R 0 ∘ₗ tupleCone R x 0)
    (g := LinearMap.id - lsingle (fun _ => x) ∘ₗ augmentation R W)
    (lhom_ext' fun v => LinearMap.ext_ring ?_) z
  change tupleBoundary R 0 (tupleCone R x 0 (single v 1)) =
    single v 1 - single (fun _ => x) (augmentation R W (single v 1))
  rw [tupleCone_single, tupleBoundary_single, Fin.sum_univ_two, augmentation_single]
  have h₀ : (Fin.cons x v : Fin 2 → W) ∘ (0 : Fin 2).succAbove = v := by
    funext i
    simp
  have h₁ : (Fin.cons x v : Fin 2 → W) ∘ (1 : Fin 2).succAbove = fun _ => x := by
    funext i
    obtain rfl := Subsingleton.elim i 0
    rfl
  rw [h₀, h₁]
  simp [sub_eq_add_neg]

open Classical in
/-- **The chains on the tuples with entries in `s`.** -/
abbrev chainsOn {W : Type u} (n : ℕ) (s : Finset W) : Submodule R (TupleChain W R n) :=
  tupleSupp W R n s

variable {R}

theorem single_mem_chainsOn {W : Type u} {n : ℕ} {s : Finset W} {v : Fin (n + 1) → W}
    (h : ∀ i, v i ∈ s) (r : R) : single v r ∈ chainsOn R n s := by
  classical
  refine single_mem_tupleSupp (fun x hx => ?_) r
  obtain ⟨i, -, rfl⟩ := mem_image.mp hx
  exact h i

/-- The tuples of a chain on `s` have their entries in `s`. -/
theorem mem_of_mem_chainsOn {W : Type u} {n : ℕ} {s : Finset W} {z : TupleChain W R n}
    (hz : z ∈ chainsOn R n s) {v : Fin (n + 1) → W} (hv : v ∈ z.support) (i : Fin (n + 1)) :
    v i ∈ s := by
  classical
  exact (mem_supported R z).1 hz hv (mem_image_of_mem v (mem_univ i))

/-- A linear map that sends the tuples of `s` into the chains on `t` sends the chains on `s`
into the chains on `t`. -/
theorem map_mem_chainsOn {n m : ℕ} {s : Finset W₁} {t : Finset W₂}
    (F : TupleChain W₁ R n →ₗ[R] TupleChain W₂ R m)
    (hF : ∀ v : Fin (n + 1) → W₁, (∀ i, v i ∈ s) → F (single v 1) ∈ chainsOn R m t)
    {z : TupleChain W₁ R n} (hz : z ∈ chainsOn R n s) : F z ∈ chainsOn R m t := by
  rw [← z.sum_single, map_finsuppSum]
  refine sum_mem fun v hv => ?_
  change F (single v (z v)) ∈ _
  rw [← smul_single_one, map_smul]
  exact Submodule.smul_mem _ _ (hF v fun i => mem_of_mem_chainsOn hz hv i)

/-- Two linear maps that agree on the tuples of `s` agree on the chains on `s`. -/
theorem eq_on_chainsOn {n : ℕ} {s : Finset W₁} {N : Type*} [AddCommGroup N] [Module R N]
    (F F' : TupleChain W₁ R n →ₗ[R] N)
    (h : ∀ v : Fin (n + 1) → W₁, (∀ i, v i ∈ s) → F (single v 1) = F' (single v 1))
    {z : TupleChain W₁ R n} (hz : z ∈ chainsOn R n s) : F z = F' z := by
  rw [← z.sum_single, map_finsuppSum, map_finsuppSum]
  refine Finset.sum_congr rfl fun v hv => ?_
  change F (single v (z v)) = F' (single v (z v))
  rw [← smul_single_one, map_smul, map_smul, h v fun i => mem_of_mem_chainsOn hz hv i]

theorem tupleBoundary_mem_chainsOn {n : ℕ} {s : Finset W₁} {z : TupleChain W₁ R (n + 1)}
    (hz : z ∈ chainsOn R (n + 1) s) : tupleBoundary R n z ∈ chainsOn R n s := by
  classical
  exact tupleBoundary_mem hz

theorem tupleCone_mem_chainsOn {n : ℕ} {s : Finset W₁} {x : W₁} (hx : x ∈ s)
    {z : TupleChain W₁ R n} (hz : z ∈ chainsOn R n s) :
    tupleCone R x n z ∈ chainsOn R (n + 1) s := by
  classical
  exact tupleCone_mem hx hz

theorem chainMap_mem_chainsOn {f : W₁ → W₂} {s : Finset W₁} {t : Finset W₂}
    (hf : ∀ w ∈ s, f w ∈ t) {n : ℕ} {z : TupleChain W₁ R n} (hz : z ∈ chainsOn R n s) :
    chainMap R f n z ∈ chainsOn R n t := by
  refine map_mem_chainsOn _ (fun v hv => ?_) hz
  rw [chainMap_single]
  exact single_mem_chainsOn (fun i => hf _ (hv i)) 1

end Chains

section Evaluation

variable {W : Type u} {G : Type} [Group G] [MulAction G W] {R : Type v} [CommRing R]
  {M : ModuleCat.{max u v} R} {ρ : Representation R G M} {K L : PreAbstractSimplicialComplex W}

/-- **The coboundary is evaluation on the boundary**, on the chains on a face of `K`. -/
theorem evalChain_tupleBoundary {n : ℕ} (c : cochains K L ρ n) {t : Finset W} (ht : t ∈ K)
    {z : TupleChain W R (n + 1)} (hz : z ∈ chainsOn R (n + 1) t) :
    evalChain c (tupleBoundary R n z) = evalChain (coboundary K L ρ n c) z := by
  refine eq_on_chainsOn (evalChain c ∘ₗ tupleBoundary R n) (evalChain (coboundary K L ρ n c))
    (fun v hv => ?_) hz
  rw [LinearMap.comp_apply, evalChain_tupleBoundary_single c ⟨t, ht, hv⟩, evalChain_single]

/-- A cochain vanishes on the chains on a face of `L`. -/
theorem evalChain_eq_zero {n : ℕ} (c : cochains K L ρ n) {t : Finset W} (ht : t ∈ L)
    {z : TupleChain W R n} (hz : z ∈ chainsOn R n t) : evalChain c z = 0 := by
  refine eq_on_chainsOn (evalChain c) 0 (fun v hv => ?_) hz
  rw [evalChain_single, value_eq_zero c ⟨t, ht, hv⟩, LinearMap.zero_apply]

/-- **Equivariance of evaluation** on a chain which lies, together with its translate, on faces
of `K`. -/
theorem evalChain_smul {n : ℕ} (c : cochains K L ρ n) (g : G) {t t' : Finset W} (ht : t ∈ K)
    (ht' : t' ∈ K) {z : TupleChain W R n} (hz : z ∈ chainsOn R n t)
    (hz' : chainMap R (g • ·) n z ∈ chainsOn R n t') :
    evalChain c (chainMap R (g • ·) n z) = ρ g (evalChain c z) := by
  have hinj : Function.Injective fun v : Fin (n + 1) → W => (g • ·) ∘ v := fun v w h =>
    funext fun i => MulAction.injective g (congrFun h i)
  change linearCombination R (value c) (mapDomain _ z) = _
  rw [linearCombination_mapDomain, evalChain, linearCombination_apply, linearCombination_apply,
    map_finsuppSum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have h : Spans K v := ⟨t, ht, fun i => mem_of_mem_chainsOn hz hv i⟩
  have hgv : ((g • ·) ∘ v) ∈ (chainMap R (g • ·) n z).support := by
    rw [mem_support_iff] at hv ⊢
    exact fun h => hv ((mapDomain_apply_of_injective hinj z v).symm.trans h)
  have h' : Spans K ((g • ·) ∘ v) := ⟨t', ht', fun i => mem_of_mem_chainsOn hz' hgv i⟩
  change z v • value c ((g • ·) ∘ v) = ρ g (z v • value c v)
  rw [map_smul, value_of_spans c h, value_of_spans c h',
    cochains_smul c g (x := ⟨v, h⟩) rfl]

end Evaluation

section Operators

variable {W₁ W₂ : Type u} {G₁ G₂ : Type} [Group G₁] [Group G₂] [MulAction G₁ W₁]
  [MulAction G₂ W₂]

/-- **Operators on tuple chains**: linear maps from `n`-tuple chains of `W₁` to `m`-tuple chains
of `W₂`, equivariant along `α`, that carry every face of `K₁` into a face of `K₂` and every face
of `L₁` into a face of `L₂`. -/
structure TupleOperator (α : G₁ →* G₂) (K₁ L₁ : PreAbstractSimplicialComplex W₁)
    (K₂ L₂ : PreAbstractSimplicialComplex W₂) (R : Type v) [CommRing R] (n m : ℕ) where
  /-- The underlying linear map. -/
  toLinearMap : TupleChain W₁ R n →ₗ[R] TupleChain W₂ R m
  /-- Equivariance along `α`. -/
  map_smul' : ∀ g z, toLinearMap (chainMap R (g • ·) n z) =
    chainMap R (α g • ·) m (toLinearMap z)
  /-- Faces of `K₁` are carried into faces of `K₂`. -/
  carries : ∀ s ∈ K₁, ∃ t ∈ K₂, ∀ z ∈ chainsOn R n s, toLinearMap z ∈ chainsOn R m t
  /-- Faces of `L₁` are carried into faces of `L₂`. -/
  carries_rel : ∀ s ∈ L₁, ∃ t ∈ L₂, ∀ z ∈ chainsOn R n s, toLinearMap z ∈ chainsOn R m t

variable {α : G₁ →* G₂} {K₁ L₁ : PreAbstractSimplicialComplex W₁}
  {K₂ L₂ : PreAbstractSimplicialComplex W₂} {R : Type v} [CommRing R]
  {M₁ M₂ : ModuleCat.{max u v} R} {ρ₁ : Representation R G₁ M₁} {ρ₂ : Representation R G₂ M₂}

theorem exists_mem_chainsOn {K : PreAbstractSimplicialComplex W₁} {n : ℕ} {v : Fin (n + 1) → W₁}
    (h : Spans K v) (r : R) : ∃ s ∈ K, single v r ∈ chainsOn R n s :=
  let ⟨s, hs, hv⟩ := h
  ⟨s, hs, single_mem_chainsOn hv r⟩

/-- **The action of an operator on cochains**: `(T* c)(v) = φ(c(T v))`, where `φ` is an
equivariant map of coefficients. -/
def TupleOperator.pull {n m : ℕ} (T : TupleOperator α K₁ L₁ K₂ L₂ R n m) (φ : M₂ →ₗ[R] M₁)
    (hφ : ∀ g m, φ (ρ₂ (α g) m) = ρ₁ g (φ m)) :
    cochains K₂ L₂ ρ₂ m →ₗ[R] cochains K₁ L₁ ρ₁ n where
  toFun c := ⟨fun v => φ (evalChain c (T.toLinearMap (single v.1 1))), fun g x y h => by
      obtain ⟨s, hs, hx⟩ := exists_mem_chainsOn (R := R) x.2 1
      obtain ⟨s', hs', hy⟩ := exists_mem_chainsOn (R := R) y.2 1
      obtain ⟨t, ht, hst⟩ := T.carries s hs
      obtain ⟨t', ht', hst'⟩ := T.carries s' hs'
      have e : single y.1 (1 : R) = chainMap R (g • ·) n (single x.1 1) := by
        rw [chainMap_single, h]
        rfl
      have hy' := hst' _ hy
      rw [e, T.map_smul'] at hy'
      change φ (evalChain c (T.toLinearMap (single y.1 1))) =
        ρ₁ g (φ (evalChain c (T.toLinearMap (single x.1 1))))
      rw [e, T.map_smul', evalChain_smul c (α g) ht ht' (hst _ hx) hy', hφ],
    fun x hx => by
      obtain ⟨s, hs, hx⟩ := exists_mem_chainsOn (R := R) hx 1
      obtain ⟨t, ht, hst⟩ := T.carries_rel s hs
      exact (congrArg φ (evalChain_eq_zero c ht (hst _ hx))).trans (map_zero φ)⟩
  map_add' a b := Subtype.ext <| funext fun v => by
    have h : ∀ z, evalChain (a + b) z = evalChain a z + evalChain b z := fun z =>
      LinearMap.congr_fun (f := evalChain (a + b)) (g := evalChain a + evalChain b)
        (lhom_ext' fun w => LinearMap.ext_ring (by
          change evalChain (a + b) (single w 1) =
            evalChain a (single w 1) + evalChain b (single w 1)
          rw [evalChain_single, evalChain_single, evalChain_single, value, value, value]
          split_ifs
          · rfl
          · rw [add_zero])) z
    exact (congrArg φ (h _)).trans (map_add φ _ _)
  map_smul' r a := Subtype.ext <| funext fun v => by
    have h : ∀ z, evalChain (r • a) z = r • evalChain a z := fun z =>
      LinearMap.congr_fun (f := evalChain (r • a)) (g := r • evalChain a)
        (lhom_ext' fun w => LinearMap.ext_ring (by
          change evalChain (r • a) (single w 1) = r • evalChain a (single w 1)
          rw [evalChain_single, evalChain_single, value, value]
          split_ifs
          · rfl
          · rw [smul_zero])) z
    exact (congrArg φ (h _)).trans (map_smul φ _ _)

theorem TupleOperator.pull_apply {n m : ℕ} (T : TupleOperator α K₁ L₁ K₂ L₂ R n m)
    (φ : M₂ →ₗ[R] M₁) (hφ : ∀ g m, φ (ρ₂ (α g) m) = ρ₁ g (φ m)) (c : cochains K₂ L₂ ρ₂ m)
    (v : Tuple K₁ n) :
    (T.pull (ρ₁ := ρ₁) φ hφ c).1 v = φ (evalChain c (T.toLinearMap (single v.1 1))) :=
  rfl

/-- The operator of a map of vertices equivariant along `α` that carries `(K₁, L₁)` into
`(K₂, L₂)`. -/
def TupleOperator.ofMap (f : W₁ → W₂) (hf : ∀ g w, f (g • w) = α g • f w)
    (hK : Carries f K₁ K₂) (hL : Carries f L₁ L₂) (R : Type v) [CommRing R] (n : ℕ) :
    TupleOperator α K₁ L₁ K₂ L₂ R n n where
  toLinearMap := chainMap R f n
  map_smul' g z := by
    rw [chainMap_chainMap, chainMap_chainMap]
    exact LinearMap.congr_fun (congrArg (chainMap R · n) (funext (hf g))) z
  carries s hs := let ⟨t, ht, h⟩ := hK hs; ⟨t, ht, fun _ => chainMap_mem_chainsOn h⟩
  carries_rel s hs := let ⟨t, ht, h⟩ := hL hs; ⟨t, ht, fun _ => chainMap_mem_chainsOn h⟩

/-- The operator of a map of vertices acts on cochains by composition with the map. -/
theorem TupleOperator.pull_ofMap (f : W₁ → W₂) (hf : ∀ g w, f (g • w) = α g • f w)
    (hK : Carries f K₁ K₂) (hL : Carries f L₁ L₂) (φ : M₂ →ₗ[R] M₁)
    (hφ : ∀ g m, φ (ρ₂ (α g) m) = ρ₁ g (φ m)) (n : ℕ) (c : cochains K₂ L₂ ρ₂ n) :
    (TupleOperator.ofMap f hf hK hL R n).pull φ hφ c = cochainsMap α f hf hK hL φ hφ n c :=
  Subtype.ext <| funext fun v => congrArg φ <| by
    change evalChain c (chainMap R f n (single v.1 1)) = _
    rw [chainMap_single, evalChain_single, value_of_spans c (hK.spans v.2)]

end Operators

section Homotopy

variable {W₁ W₂ : Type u} {R : Type v} [CommRing R]

/-- **The cone recursion**: the homotopy between two families `F`, `G` of maps of tuple chains,
`D[v₀, …, vₙ] = f(v₀) · (G v − F v − D(∂v))`. -/
def carrierHomotopy (F G : ∀ n, TupleChain W₁ R n →ₗ[R] TupleChain W₂ R n) (f : W₁ → W₂) :
    ∀ n, TupleChain W₁ R n →ₗ[R] TupleChain W₂ R (n + 1)
  | 0 => linearCombination R fun v => tupleCone R (f (v 0)) 0 (G 0 (single v 1) - F 0 (single v 1))
  | n + 1 => linearCombination R fun v => tupleCone R (f (v 0)) (n + 1)
      (G (n + 1) (single v 1) - F (n + 1) (single v 1) -
        carrierHomotopy F G f n (tupleBoundary R n (single v 1)))

variable {F G : ∀ n, TupleChain W₁ R n →ₗ[R] TupleChain W₂ R n} {f : W₁ → W₂}

theorem carrierHomotopy_zero_single (v : Fin 1 → W₁) :
    carrierHomotopy F G f 0 (single v 1) =
      tupleCone R (f (v 0)) 0 (G 0 (single v 1) - F 0 (single v 1)) := by
  rw [carrierHomotopy, linearCombination_single, one_smul]

theorem carrierHomotopy_succ_single {n : ℕ} (v : Fin (n + 2) → W₁) :
    carrierHomotopy F G f (n + 1) (single v 1) = tupleCone R (f (v 0)) (n + 1)
      (G (n + 1) (single v 1) - F (n + 1) (single v 1) -
        carrierHomotopy F G f n (tupleBoundary R n (single v 1))) := by
  rw [carrierHomotopy, linearCombination_single, one_smul]

/-- **The homotopy respects carriers**: if `F`, `G` send the chains on `s` into the chains on `t`
and `f` sends `s` into `t`, then `D` sends the chains on `s` into the chains on `t`. -/
theorem carrierHomotopy_mem {s : Finset W₁} {t : Finset W₂}
    (hF : ∀ n, ∀ z ∈ chainsOn R n s, F n z ∈ chainsOn R n t)
    (hG : ∀ n, ∀ z ∈ chainsOn R n s, G n z ∈ chainsOn R n t) (hf : ∀ w ∈ s, f w ∈ t) (n : ℕ) :
    ∀ z ∈ chainsOn R n s, carrierHomotopy F G f n z ∈ chainsOn R (n + 1) t := by
  induction n with
  | zero =>
    refine fun z hz => map_mem_chainsOn _ (fun v hv => ?_) hz
    have h := single_mem_chainsOn hv (1 : R)
    rw [carrierHomotopy_zero_single]
    exact tupleCone_mem_chainsOn (hf _ (hv 0)) (sub_mem (hG _ _ h) (hF _ _ h))
  | succ n ih =>
    refine fun z hz => map_mem_chainsOn _ (fun v hv => ?_) hz
    have h := single_mem_chainsOn hv (1 : R)
    rw [carrierHomotopy_succ_single]
    exact tupleCone_mem_chainsOn (hf _ (hv 0)) (sub_mem (sub_mem (hG _ _ h) (hF _ _ h))
      (ih _ (tupleBoundary_mem_chainsOn h)))

/-- **The homotopy is natural**: if `F`, `G` and `f` commute with maps `e₁`, `e₂` of vertices,
so does `D`. -/
theorem carrierHomotopy_chainMap (e₁ : W₁ → W₁) (e₂ : W₂ → W₂)
    (hF : ∀ n z, F n (chainMap R e₁ n z) = chainMap R e₂ n (F n z))
    (hG : ∀ n z, G n (chainMap R e₁ n z) = chainMap R e₂ n (G n z))
    (hf : ∀ w, f (e₁ w) = e₂ (f w)) (n : ℕ) (z : TupleChain W₁ R n) :
    carrierHomotopy F G f n (chainMap R e₁ n z) =
      chainMap R e₂ (n + 1) (carrierHomotopy F G f n z) := by
  induction n with
  | zero =>
    refine LinearMap.congr_fun (f := carrierHomotopy F G f 0 ∘ₗ chainMap R e₁ 0)
      (g := chainMap R e₂ 1 ∘ₗ carrierHomotopy F G f 0) (lhom_ext' fun v => LinearMap.ext_ring ?_) z
    change carrierHomotopy F G f 0 (chainMap R e₁ 0 (single v 1)) =
      chainMap R e₂ 1 (carrierHomotopy F G f 0 (single v 1))
    rw [carrierHomotopy_zero_single, chainMap_tupleCone, map_sub, ← hF, ← hG, chainMap_single,
      carrierHomotopy_zero_single, Function.comp_apply, hf]
  | succ n ih =>
    refine LinearMap.congr_fun (f := carrierHomotopy F G f (n + 1) ∘ₗ chainMap R e₁ (n + 1))
      (g := chainMap R e₂ (n + 2) ∘ₗ carrierHomotopy F G f (n + 1))
      (lhom_ext' fun v => LinearMap.ext_ring ?_) z
    change carrierHomotopy F G f (n + 1) (chainMap R e₁ (n + 1) (single v 1)) =
      chainMap R e₂ (n + 2) (carrierHomotopy F G f (n + 1) (single v 1))
    rw [carrierHomotopy_succ_single, chainMap_tupleCone, map_sub (chainMap R e₂ (n + 1)),
      map_sub (chainMap R e₂ (n + 1)), ← hF, ← hG, ← ih, ← tupleBoundary_chainMap, chainMap_single,
      carrierHomotopy_succ_single, Function.comp_apply, hf]

/-- The term `D ∘ ∂` of the homotopy identity, `0` in degree `0`. -/
def carrierHomotopyLower (F G : ∀ n, TupleChain W₁ R n →ₗ[R] TupleChain W₂ R n) (f : W₁ → W₂) :
    ∀ n, TupleChain W₁ R n →ₗ[R] TupleChain W₂ R n
  | 0 => 0
  | n + 1 => carrierHomotopy F G f n ∘ₗ tupleBoundary R n

theorem carrierHomotopyLower_tupleBoundary (n : ℕ) (z : TupleChain W₁ R (n + 1)) :
    carrierHomotopyLower F G f n (tupleBoundary R n z) = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [carrierHomotopyLower, LinearMap.comp_apply, tupleBoundary_tupleBoundary, map_zero]

/-- **The homotopy identity** `∂D + D∂ = G − F` on the chains on `s`, for families `F`, `G` that
commute with the boundary there and agree on the augmentation. -/
theorem tupleBoundary_carrierHomotopy {s : Finset W₁}
    (hF : ∀ n, ∀ z ∈ chainsOn R (n + 1) s, tupleBoundary R n (F (n + 1) z) =
      F n (tupleBoundary R n z))
    (hG : ∀ n, ∀ z ∈ chainsOn R (n + 1) s, tupleBoundary R n (G (n + 1) z) =
      G n (tupleBoundary R n z))
    (hε : ∀ z ∈ chainsOn R 0 s, augmentation R W₂ (F 0 z) = augmentation R W₂ (G 0 z)) (n : ℕ) :
    ∀ z ∈ chainsOn R n s, tupleBoundary R n (carrierHomotopy F G f n z) +
      carrierHomotopyLower F G f n z = G n z - F n z := by
  induction n with
  | zero =>
    refine fun z hz => eq_on_chainsOn
      (tupleBoundary R 0 ∘ₗ carrierHomotopy F G f 0 + carrierHomotopyLower F G f 0)
      (G 0 - F 0) (fun v hv => ?_) hz
    change tupleBoundary R 0 (carrierHomotopy F G f 0 (single v 1)) + 0 =
      G 0 (single v 1) - F 0 (single v 1)
    rw [carrierHomotopy_zero_single, tupleBoundary_tupleCone_zero, map_sub,
      hε _ (single_mem_chainsOn hv 1), sub_self, single_zero, sub_zero, add_zero]
  | succ n ih =>
    refine fun z hz => eq_on_chainsOn
      (tupleBoundary R (n + 1) ∘ₗ carrierHomotopy F G f (n + 1) +
        carrierHomotopyLower F G f (n + 1)) (G (n + 1) - F (n + 1)) (fun v hv => ?_) hz
    have h := single_mem_chainsOn hv (1 : R)
    have key := ih _ (tupleBoundary_mem_chainsOn h)
    rw [carrierHomotopyLower_tupleBoundary, add_zero] at key
    change tupleBoundary R (n + 1) (carrierHomotopy F G f (n + 1) (single v 1)) +
      carrierHomotopy F G f n (tupleBoundary R n (single v 1)) =
        G (n + 1) (single v 1) - F (n + 1) (single v 1)
    rw [carrierHomotopy_succ_single, tupleBoundary_tupleCone, map_sub (tupleBoundary R n),
      map_sub (tupleBoundary R n), hG _ _ h, hF _ _ h, key, sub_self, map_zero, sub_zero,
      sub_add_cancel]

end Homotopy

section Invariance

variable {W₁ W₂ : Type u} {G₁ G₂ : Type} [Group G₁] [Group G₂] [MulAction G₁ W₁]
  [MulAction G₂ W₂] {α : G₁ →* G₂} {K₁ L₁ : PreAbstractSimplicialComplex W₁}
  {K₂ L₂ : PreAbstractSimplicialComplex W₂} {R : Type v} [CommRing R]
  {M₁ M₂ : ModuleCat.{max u v} R} {ρ₁ : Representation R G₁ M₁} {ρ₂ : Representation R G₂ M₂}

/-- **The homotopy operator** between two families `F`, `G` of operators with a common carrier. -/
def homotopyOperator (F G : ∀ n, TupleOperator α K₁ L₁ K₂ L₂ R n n) (f : W₁ → W₂)
    (hf : ∀ g w, f (g • w) = α g • f w)
    (hK : ∀ s ∈ K₁, ∃ t ∈ K₂, (∀ w ∈ s, f w ∈ t) ∧ ∀ n, ∀ z ∈ chainsOn R n s,
      (F n).toLinearMap z ∈ chainsOn R n t ∧ (G n).toLinearMap z ∈ chainsOn R n t)
    (hL : ∀ s ∈ L₁, ∃ t ∈ L₂, (∀ w ∈ s, f w ∈ t) ∧ ∀ n, ∀ z ∈ chainsOn R n s,
      (F n).toLinearMap z ∈ chainsOn R n t ∧ (G n).toLinearMap z ∈ chainsOn R n t) (n : ℕ) :
    TupleOperator α K₁ L₁ K₂ L₂ R n (n + 1) where
  toLinearMap := carrierHomotopy (fun n => (F n).toLinearMap) (fun n => (G n).toLinearMap) f n
  map_smul' g := carrierHomotopy_chainMap _ _ (fun n => (F n).map_smul' g)
    (fun n => (G n).map_smul' g) (hf g) n
  carries s hs := let ⟨t, ht, h, h'⟩ := hK s hs
    ⟨t, ht, carrierHomotopy_mem (fun n z hz => (h' n z hz).1) (fun n z hz => (h' n z hz).2) h n⟩
  carries_rel s hs := let ⟨t, ht, h, h'⟩ := hL s hs
    ⟨t, ht, carrierHomotopy_mem (fun n z hz => (h' n z hz).1) (fun n z hz => (h' n z hz).2) h n⟩

/-- A cocycle vanishes on the boundaries of the chains on a face. -/
theorem evalChain_tupleBoundary_eq_zero {n : ℕ} (c : cocycles K₂ L₂ ρ₂ n) {t : Finset W₂}
    (ht : t ∈ K₂) {z : TupleChain W₂ R (n + 1)} (hz : z ∈ chainsOn R (n + 1) t) :
    evalChain c.1 (tupleBoundary R n z) = 0 := by
  rw [evalChain_tupleBoundary c.1 ht hz, mem_cocycles.1 c.2]
  refine eq_on_chainsOn (evalChain (0 : cochains K₂ L₂ ρ₂ (n + 1))) 0 (fun w hw => ?_) hz
  rw [evalChain_single, value_of_spans _ ⟨t, ht, hw⟩]
  rfl

/-- The values of a cocycle on `F z` and `G z` differ by its value on `D(∂z)`, for
families that commute with the boundary on the chains on the face `s`. -/
theorem evalChain_carrierHomotopyLower_of_mem {F G : ∀ n, TupleChain W₁ R n →ₗ[R] TupleChain W₂ R n}
    {f : W₁ → W₂} {s : Finset W₁} {t : Finset W₂} (ht : t ∈ K₂)
    (hF : ∀ n, ∀ z ∈ chainsOn R (n + 1) s, tupleBoundary R n (F (n + 1) z) =
      F n (tupleBoundary R n z))
    (hG : ∀ n, ∀ z ∈ chainsOn R (n + 1) s, tupleBoundary R n (G (n + 1) z) =
      G n (tupleBoundary R n z))
    (hε : ∀ z ∈ chainsOn R 0 s, augmentation R W₂ (F 0 z) = augmentation R W₂ (G 0 z))
    (hFt : ∀ n, ∀ z ∈ chainsOn R n s, F n z ∈ chainsOn R n t)
    (hGt : ∀ n, ∀ z ∈ chainsOn R n s, G n z ∈ chainsOn R n t) (hf : ∀ w ∈ s, f w ∈ t) {n : ℕ}
    (c : cocycles K₂ L₂ ρ₂ n) {z : TupleChain W₁ R n} (hz : z ∈ chainsOn R n s) :
    evalChain c.1 (G n z) =
      evalChain c.1 (F n z) + evalChain c.1 (carrierHomotopyLower F G f n z) := by
  have h₁ := tupleBoundary_carrierHomotopy (f := f) (s := s) hF hG hε n z hz
  have h₂ := evalChain_tupleBoundary_eq_zero c ht (carrierHomotopy_mem hFt hGt hf n z hz)
  rw [sub_eq_iff_eq_add'.1 h₁.symm, map_add, map_add, h₂, zero_add]

/-- The values of a cocycle on `F z` and `G z` differ by its value on `D(∂z)`. -/
theorem evalChain_carrierHomotopyLower {F G : ∀ n, TupleChain W₁ R n →ₗ[R] TupleChain W₂ R n}
    {f : W₁ → W₂} {s : Finset W₁} {t : Finset W₂} (ht : t ∈ K₂)
    (hF : ∀ n z, tupleBoundary R n (F (n + 1) z) = F n (tupleBoundary R n z))
    (hG : ∀ n z, tupleBoundary R n (G (n + 1) z) = G n (tupleBoundary R n z))
    (hε : ∀ z, augmentation R W₂ (F 0 z) = augmentation R W₂ (G 0 z))
    (hFt : ∀ n, ∀ z ∈ chainsOn R n s, F n z ∈ chainsOn R n t)
    (hGt : ∀ n, ∀ z ∈ chainsOn R n s, G n z ∈ chainsOn R n t) (hf : ∀ w ∈ s, f w ∈ t) {n : ℕ}
    (c : cocycles K₂ L₂ ρ₂ n) {z : TupleChain W₁ R n} (hz : z ∈ chainsOn R n s) :
    evalChain c.1 (G n z) =
      evalChain c.1 (F n z) + evalChain c.1 (carrierHomotopyLower F G f n z) :=
  evalChain_carrierHomotopyLower_of_mem ht (fun n z _ => hF n z) (fun n z _ => hG n z)
    (fun z _ => hε z) hFt hGt hf c hz

/-- **Operators with a common carrier have the same effect on classes**: let `F n`, `G n` be
operators that commute with the boundary and agree on the augmentation on the chains on every face
of `K₁`, and carry the chains on each face `s` of `K₁` (of `L₁`), together with `f s` for an
equivariant map `f` of vertices, into the chains on one face of `K₂` (of `L₂`). If `a`, `b` are the
cocycles `F* c`, `G* c` of a cocycle `c`, then `a` and `b` have the same class. -/
theorem cocycleClass_pull_eq_of_carried (F G : ∀ n, TupleOperator α K₁ L₁ K₂ L₂ R n n)
    (f : W₁ → W₂) (hf : ∀ g w, f (g • w) = α g • f w)
    (hF : ∀ s ∈ K₁, ∀ n, ∀ z ∈ chainsOn R (n + 1) s,
      tupleBoundary R n ((F (n + 1)).toLinearMap z) = (F n).toLinearMap (tupleBoundary R n z))
    (hG : ∀ s ∈ K₁, ∀ n, ∀ z ∈ chainsOn R (n + 1) s,
      tupleBoundary R n ((G (n + 1)).toLinearMap z) = (G n).toLinearMap (tupleBoundary R n z))
    (hε : ∀ s ∈ K₁, ∀ z ∈ chainsOn R 0 s, augmentation R W₂ ((F 0).toLinearMap z) =
      augmentation R W₂ ((G 0).toLinearMap z))
    (hK : ∀ s ∈ K₁, ∃ t ∈ K₂, (∀ w ∈ s, f w ∈ t) ∧ ∀ n, ∀ z ∈ chainsOn R n s,
      (F n).toLinearMap z ∈ chainsOn R n t ∧ (G n).toLinearMap z ∈ chainsOn R n t)
    (hL : ∀ s ∈ L₁, ∃ t ∈ L₂, (∀ w ∈ s, f w ∈ t) ∧ ∀ n, ∀ z ∈ chainsOn R n s,
      (F n).toLinearMap z ∈ chainsOn R n t ∧ (G n).toLinearMap z ∈ chainsOn R n t)
    (φ : M₂ →ₗ[R] M₁) (hφ : ∀ g m, φ (ρ₂ (α g) m) = ρ₁ g (φ m)) {n : ℕ}
    (c : cocycles K₂ L₂ ρ₂ n) (a b : cocycles K₁ L₁ ρ₁ n)
    (ha : a.1 = (F n).pull φ hφ c.1) (hb : b.1 = (G n).pull φ hφ c.1) :
    cocycleClass K₁ L₁ ρ₁ n a = cocycleClass K₁ L₁ ρ₁ n b := by
  have key : ∀ v : Tuple K₁ n, evalChain c.1 ((G n).toLinearMap (single v.1 1)) =
      evalChain c.1 ((F n).toLinearMap (single v.1 1)) + evalChain c.1
        (carrierHomotopyLower (fun n => (F n).toLinearMap) (fun n => (G n).toLinearMap) f n
          (single v.1 1)) := fun v => by
    obtain ⟨s, hs, hv⟩ := exists_mem_chainsOn (R := R) v.2 1
    obtain ⟨t, ht, h, h'⟩ := hK s hs
    exact evalChain_carrierHomotopyLower_of_mem (F := fun n => (F n).toLinearMap)
      (G := fun n => (G n).toLinearMap) ht (hF s hs) (hG s hs) (hε s hs)
      (fun n z hz => (h' n z hz).1) (fun n z hz => (h' n z hz).2) h c hv
  cases n with
  | zero =>
    refine congrArg _ (Subtype.ext ?_)
    rw [ha, hb]
    refine Subtype.ext (funext fun v => congrArg φ ?_)
    rw [key v]
    exact ((congrArg _ (map_zero (evalChain c.1))).trans (add_zero _)).symm
  | succ n =>
    refine (cocycleClass_eq_of_sub ((homotopyOperator F G f hf hK hL n).pull φ hφ c.1) ?_).symm
    rw [ha, hb]
    refine Subtype.ext (funext fun v => ?_)
    rw [coboundary_apply]
    change φ _ - φ _ = _
    rw [key v, map_add, add_sub_cancel_left]
    change φ (evalChain c.1 ((homotopyOperator F G f hf hK hL n).toLinearMap
      (tupleBoundary R n (single v.1 1)))) = _
    rw [tupleBoundary_single, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, map_smul]
    rfl

/-- **Operators with a common carrier have the same effect on classes**, for operators that commute
with the boundary on all chains: let `F n`, `G n` be operators that commute with the boundary, agree
on the augmentation, and carry the chains on each face `s` of `K₁` (of `L₁`), together with `f s`
for an equivariant map `f` of vertices, into the chains on one face of `K₂` (of `L₂`). If `a`, `b`
are the cocycles `F* c`, `G* c` of a cocycle `c`, then `a` and `b` have the same class. -/
theorem cocycleClass_pull_eq (F G : ∀ n, TupleOperator α K₁ L₁ K₂ L₂ R n n) (f : W₁ → W₂)
    (hf : ∀ g w, f (g • w) = α g • f w)
    (hF : ∀ n z, tupleBoundary R n ((F (n + 1)).toLinearMap z) =
      (F n).toLinearMap (tupleBoundary R n z))
    (hG : ∀ n z, tupleBoundary R n ((G (n + 1)).toLinearMap z) =
      (G n).toLinearMap (tupleBoundary R n z))
    (hε : ∀ z, augmentation R W₂ ((F 0).toLinearMap z) =
      augmentation R W₂ ((G 0).toLinearMap z))
    (hK : ∀ s ∈ K₁, ∃ t ∈ K₂, (∀ w ∈ s, f w ∈ t) ∧ ∀ n, ∀ z ∈ chainsOn R n s,
      (F n).toLinearMap z ∈ chainsOn R n t ∧ (G n).toLinearMap z ∈ chainsOn R n t)
    (hL : ∀ s ∈ L₁, ∃ t ∈ L₂, (∀ w ∈ s, f w ∈ t) ∧ ∀ n, ∀ z ∈ chainsOn R n s,
      (F n).toLinearMap z ∈ chainsOn R n t ∧ (G n).toLinearMap z ∈ chainsOn R n t)
    (φ : M₂ →ₗ[R] M₁) (hφ : ∀ g m, φ (ρ₂ (α g) m) = ρ₁ g (φ m)) {n : ℕ}
    (c : cocycles K₂ L₂ ρ₂ n) (a b : cocycles K₁ L₁ ρ₁ n)
    (ha : a.1 = (F n).pull φ hφ c.1) (hb : b.1 = (G n).pull φ hφ c.1) :
    cocycleClass K₁ L₁ ρ₁ n a = cocycleClass K₁ L₁ ρ₁ n b :=
  cocycleClass_pull_eq_of_carried F G f hf (fun _ _ n z _ => hF n z) (fun _ _ n z _ => hG n z)
    (fun _ _ z _ => hε z) hK hL φ hφ c a b ha hb

/-- **Contiguous maps of vertices**: the images of every face of `K` under `f` and `f'` lie
together in a face of `K'`. -/
def Contiguous (f f' : W₁ → W₂) (K : PreAbstractSimplicialComplex W₁)
    (K' : PreAbstractSimplicialComplex W₂) : Prop :=
  ∀ ⦃s : Finset W₁⦄, s ∈ K → ∃ t ∈ K', ∀ w ∈ s, f w ∈ t ∧ f' w ∈ t

/-- **Contiguous equivariant maps induce the same map** in equivariant tuple cohomology. -/
theorem tupleCohomologyMap_eq_of_contiguous {f f' : W₁ → W₂}
    (hf : ∀ g w, f (g • w) = α g • f w) (hf' : ∀ g w, f' (g • w) = α g • f' w)
    (hK : Carries f K₁ K₂) (hL : Carries f L₁ L₂) (hK' : Carries f' K₁ K₂)
    (hL' : Carries f' L₁ L₂) (hKc : Contiguous f f' K₁ K₂) (hLc : Contiguous f f' L₁ L₂)
    (φ : M₂ →ₗ[R] M₁) (hφ : ∀ g m, φ (ρ₂ (α g) m) = ρ₁ g (φ m)) (n : ℕ) :
    tupleCohomologyMap (L₁ := L₁) (L₂ := L₂) α f hf hK hL φ hφ n =
      tupleCohomologyMap α f' hf' hK' hL' φ hφ n := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨c, rfl⟩ := exists_cocycleClass x
  rw [tupleCohomologyMap_cocycleClass, tupleCohomologyMap_cocycleClass]
  refine cocycleClass_pull_eq (TupleOperator.ofMap f hf hK hL R)
    (TupleOperator.ofMap f' hf' hK' hL' R) f hf (fun n z => tupleBoundary_chainMap R f z)
    (fun n z => tupleBoundary_chainMap R f' z) (fun z => ?_) (fun s hs => ?_) (fun s hs => ?_)
    φ hφ c _ _ (TupleOperator.pull_ofMap f hf hK hL φ hφ n c.1).symm
    (TupleOperator.pull_ofMap f' hf' hK' hL' φ hφ n c.1).symm
  · change linearCombination R _ (mapDomain _ z) = linearCombination R _ (mapDomain _ z)
    rw [linearCombination_mapDomain, linearCombination_mapDomain]
    rfl
  · obtain ⟨t, ht, h⟩ := hKc hs
    exact ⟨t, ht, fun w hw => (h w hw).1, fun n z hz =>
      ⟨chainMap_mem_chainsOn (fun w hw => (h w hw).1) hz,
        chainMap_mem_chainsOn (fun w hw => (h w hw).2) hz⟩⟩
  · obtain ⟨t, ht, h⟩ := hLc hs
    exact ⟨t, ht, fun w hw => (h w hw).1, fun n z hz =>
      ⟨chainMap_mem_chainsOn (fun w hw => (h w hw).1) hz,
        chainMap_mem_chainsOn (fun w hw => (h w hw).2) hz⟩⟩

end Invariance

end TopComb.CechBorel
