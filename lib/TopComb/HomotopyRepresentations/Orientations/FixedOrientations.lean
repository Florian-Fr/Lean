module

public import TopComb.EquivariantHomotopy.HomotopyRepDegree.CoherentOrientation
public import TopComb.HomotopyRepresentations.Orientations.JoinOrientation

/-!
# Orientations of joins of homotopy representations

An orientation of a homotopy representation `X` with dimension function `n(H) = d(H)` consists of
generators of the groups `H^{d(H)}(CX^H, X^H; ℤ)` for all subgroups `H`. The orientation of a join
`X * Y` is given at `H` by the orientation of `X^H * Y^H = (X * Y)^H`. It is associative, and the
degrees of joins of maps, of translations and of inclusions of fixed sets are products.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open ContinuousMap (HomotopyEquiv)

universe u v

namespace TopComb.ConeCohomology

open HomotopySphere PairJoin

variable {G : Type v} [Group G] {X Y Z X' Y' : Type u} [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace Y] [MulAction G Y] [TopologicalSpace Z] [MulAction G Z]
  [TopologicalSpace X'] [MulAction G X'] [TopologicalSpace Y'] [MulAction G Y']
  {H K : Subgroup G} {m n k : ℕ} (ι : SphereGenerators.{u})

/-- The fixed set of a join is a homotopy sphere. -/
theorem hasIndex_fixed_join (hX : HasIndex (fixedPoints H X) m)
    (hY : HasIndex (fixedPoints H Y) n) : HasIndex (fixedPoints H (PairJoin X Y)) (m + n) :=
  ⟨(PairJoin.fixed H).toHomotopyEquiv.trans (hX.join hY).some⟩

/-- The orientation of `(X * Y)^H = X^H * Y^H` which is given by orientations of `X^H` and
`Y^H`. -/
def ConeOrientation.fixedJoin (hX : HasIndex (fixedPoints H X) m)
    (hY : HasIndex (fixedPoints H Y) n) (a : ConeOrientation (fixedPoints H X) m)
    (b : ConeOrientation (fixedPoints H Y) n) :
    ConeOrientation (fixedPoints H (PairJoin X Y)) (m + n) :=
  (a.join ι hX hY b).push (PairJoin.fixed H).symm.toHomotopyEquiv

variable {ι}

theorem coneDegree_fixed_symm (hX : HasIndex (fixedPoints H X) m)
    (hY : HasIndex (fixedPoints H Y) n) (a : ConeOrientation (fixedPoints H X) m)
    (b : ConeOrientation (fixedPoints H Y) n) :
    coneDegree (a.join ι hX hY b) (a.fixedJoin ι hX hY b)
      ⟨(PairJoin.fixed H).symm, Homeomorph.continuous _⟩ = 1 :=
  ConeOrientation.coneDegree_push _ _

/-- The homeomorphism `(X * Y)^H ≃ X^H * Y^H` has degree one. -/
theorem coneDegree_fixed (hX : HasIndex (fixedPoints H X) m)
    (hY : HasIndex (fixedPoints H Y) n) (a : ConeOrientation (fixedPoints H X) m)
    (b : ConeOrientation (fixedPoints H Y) n) :
    coneDegree (a.fixedJoin ι hX hY b) (a.join ι hX hY b)
      ⟨PairJoin.fixed H, Homeomorph.continuous _⟩ = 1 := by
  have h := coneDegree_mul_symm (a.fixedJoin ι hX hY b) (a.join ι hX hY b)
    (PairJoin.fixed H).toHomotopyEquiv
  exact (mul_one _).symm.trans
    ((congrArg (_ * ·) (coneDegree_fixed_symm hX hY a b).symm).trans h)

/-- The degree of a map `(X * Y)^H → (X' * Y')^K` which is a join of two maps is the product of
the degrees. -/
theorem coneDegree_fixedJoin (hX : HasIndex (fixedPoints H X) m)
    (hY : HasIndex (fixedPoints H Y) n) (hX' : HasIndex (fixedPoints K X') m)
    (hY' : HasIndex (fixedPoints K Y') n) (a : ConeOrientation (fixedPoints H X) m)
    (b : ConeOrientation (fixedPoints H Y) n) (a' : ConeOrientation (fixedPoints K X') m)
    (b' : ConeOrientation (fixedPoints K Y') n)
    (F : C(fixedPoints H (PairJoin X Y), fixedPoints K (PairJoin X' Y')))
    (f : C(fixedPoints H X, fixedPoints K X')) (g : C(fixedPoints H Y, fixedPoints K Y'))
    (hF : ∀ x, PairJoin.fixed K (F x) = map f g (PairJoin.fixed H x)) :
    coneDegree (a.fixedJoin ι hX hY b) (a'.fixedJoin ι hX' hY' b') F =
      coneDegree a a' f * coneDegree b b' g := by
  have h : (⟨PairJoin.fixed K, Homeomorph.continuous _⟩ : C(_, _)).comp F =
      (map f g).comp ⟨PairJoin.fixed H, Homeomorph.continuous _⟩ := ContinuousMap.ext hF
  have h' := congrArg (coneDegree (a.fixedJoin ι hX hY b) (a'.join ι hX' hY' b')) h
  rwa [coneDegree_comp _ (a'.fixedJoin ι hX' hY' b'), coneDegree_comp _ (a.join ι hX hY b),
    coneDegree_fixed, coneDegree_fixed, one_mul, mul_one, coneDegree_join] at h'

/-- The restriction of the homeomorphism `(X * Y) * Z ≃ X * (Y * Z)` to the fixed sets of `H`. -/
def assocFixed (X Y Z : Type u) [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y]
    [MulAction G Y] [TopologicalSpace Z] [MulAction G Z] (H : Subgroup G) :
    C(fixedPoints H (PairJoin (PairJoin X Y) Z), fixedPoints H (PairJoin X (PairJoin Y Z))) where
  toFun p := ⟨assoc X Y Z p, fun h => by
    rw [Subgroup.smul_def]
    exact (smul_assocFun (h : G) p.1).symm.trans (congrArg assocFun (p.2 h))⟩
  continuous_toFun := ((assoc X Y Z).continuous.comp continuous_subtype_val).subtype_mk _

/-- **The orientation of joins is associative** at every subgroup. -/
theorem coneDegree_assocFixed (hX : HasIndex (fixedPoints H X) m)
    (hY : HasIndex (fixedPoints H Y) n) (hZ : HasIndex (fixedPoints H Z) k)
    (a : ConeOrientation (fixedPoints H X) m) (b : ConeOrientation (fixedPoints H Y) n)
    (c : ConeOrientation (fixedPoints H Z) k) :
    coneDegree (((a.fixedJoin ι hX hY b).fixedJoin ι (hasIndex_fixed_join hX hY) hZ c).cast
        (add_assoc m n k))
      (a.fixedJoin ι hX (hasIndex_fixed_join hY hZ) (b.fixedJoin ι hY hZ c))
      (assocFixed X Y Z H) = 1 := by
  let hXY := hasIndex_fixed_join hX hY
  let hYZ := hasIndex_fixed_join hY hZ
  let p : C(fixedPoints H (PairJoin (PairJoin X Y) Z), PairJoin (PairJoin (fixedPoints H X)
      (fixedPoints H Y)) (fixedPoints H Z)) :=
    (map ⟨PairJoin.fixed H, Homeomorph.continuous _⟩ (.id _)).comp
      ⟨PairJoin.fixed H, Homeomorph.continuous _⟩
  let q : C(fixedPoints H (PairJoin X (PairJoin Y Z)), PairJoin (fixedPoints H X)
      (PairJoin (fixedPoints H Y) (fixedPoints H Z))) :=
    (map (.id _) ⟨PairJoin.fixed H, Homeomorph.continuous _⟩).comp
      ⟨PairJoin.fixed H, Homeomorph.continuous _⟩
  have hp : coneDegree ((a.fixedJoin ι hX hY b).fixedJoin ι hXY hZ c)
      ((a.join ι hX hY b).join ι (hX.join hY) hZ c) p = 1 := by
    rw [coneDegree_comp _ ((a.fixedJoin ι hX hY b).join ι hXY hZ c), coneDegree_join,
      coneDegree_fixed, coneDegree_fixed, coneDegree_id, mul_one, mul_one]
  have hq : coneDegree (a.fixedJoin ι hX hYZ (b.fixedJoin ι hY hZ c))
      (a.join ι hX (hY.join hZ) (b.join ι hY hZ c)) q = 1 := by
    rw [coneDegree_comp _ (a.join ι hX hYZ (b.fixedJoin ι hY hZ c)), coneDegree_join,
      coneDegree_fixed, coneDegree_fixed, coneDegree_id, mul_one, mul_one]
  have h : q.comp (assocFixed X Y Z H) =
      (⟨assoc _ _ _, Homeomorph.continuous _⟩ : C(_, _)).comp p := rfl
  have h' := congrArg (coneDegree (((a.fixedJoin ι hX hY b).fixedJoin ι hXY hZ c).cast
    (add_assoc m n k)) (a.join ι hX (hY.join hZ) (b.join ι hY hZ c))) h
  rwa [coneDegree_comp _ (a.fixedJoin ι hX hYZ (b.fixedJoin ι hY hZ c)), hq, one_mul,
    coneDegree_comp _ (((a.join ι hX hY b).join ι (hX.join hY) hZ c).cast (add_assoc m n k)),
    coneDegree_assoc, one_mul, coneDegree_cast, hp] at h'

end TopComb.ConeCohomology

namespace TopComb.HomotopyRep

open HomotopySphere ConeCohomology PairJoin

/-- **An orientation** of a space `X` whose fixed sets `X^H` are homotopy `(d(H) - 1)`-spheres
(p. 169): a generator of `H^{d(H)}(CX^H, X^H; ℤ)` for every subgroup `H`. -/
abbrev FixedOrientation {G : Type v} [Group G] (X : Type u) [TopologicalSpace X] [MulAction G X]
    (d : Subgroup G → ℕ) : Type (max u v) :=
  ∀ H : Subgroup G, ConeOrientation (fixedPoints H X) (d H)

section General

variable {G : Type v} [Group G] {X Y Z : Type u} [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace Y] [MulAction G Y] [TopologicalSpace Z] [MulAction G Z]
  {d d' d'' : Subgroup G → ℕ} (ι : SphereGenerators.{u})

/-- **The orientation of a join** of two oriented homotopy representations. -/
def FixedOrientation.join (hX : ∀ H : Subgroup G, HasIndex (fixedPoints H X) (d H))
    (hY : ∀ H : Subgroup G, HasIndex (fixedPoints H Y) (d' H)) (o : FixedOrientation X d)
    (o' : FixedOrientation Y d') : FixedOrientation (PairJoin X Y) (d + d') :=
  fun H => (o H).fixedJoin ι (hX H) (hY H) (o' H)

variable {ι}

/-- **The orientation behaviour of an oriented join**: translation by `w ∈ WH` multiplies the
generator of the join at `H` by the product of the two orientation behaviours. -/
theorem FixedOrientation.pull_join [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    (hX : ∀ H : Subgroup G, HasIndex (fixedPoints H X) (d H))
    (hY : ∀ H : Subgroup G, HasIndex (fixedPoints H Y) (d' H))
    (o : FixedOrientation X d) (o' : FixedOrientation Y d') (H : Subgroup G)
    (w : NormalizerQuotient H) :
    pull (weylTranslate (PairJoin X Y) H w) (d H + d' H) ((o.join ι hX hY o' H).symm 1) =
      ((orientationBehaviour X H (d H) w : ℤ) * (orientationBehaviour Y H (d' H) w : ℤ)) •
        (o.join ι hX hY o' H).symm 1 := by
  have h : coneDegree (o.join ι hX hY o' H) (o.join ι hX hY o' H)
      (weylTranslate (PairJoin X Y) H w) = _ :=
    coneDegree_fixedJoin (hX H) (hY H) (hX H) (hY H) (o H) (o' H) (o H) (o' H) _
      (weylTranslate X H w) (weylTranslate Y H w) (fun x => by
        induction w using QuotientGroup.induction_on with | H k =>
        exact PairJoin.ext rfl (fun _ _ => rfl) fun _ _ => rfl)
  refine (pull_symm_apply (o.join ι hX hY o' H) (o.join ι hX hY o' H) _ 1).trans ?_
  rw [h, one_mul, coneDegree_self (hX H), coneDegree_self (hY H), ← map_zsmul]
  exact congrArg _ (mul_one _).symm

/-- **The orientation of joins is associative**: the homeomorphism `(X * Y) * Z ≃ X * (Y * Z)`
has degree one on all fixed sets. The dimension functions `(d + d') + d''` and `d + (d' + d'')`
are identified. -/
theorem FixedOrientation.coneDegree_join_assoc
    (hX : ∀ H : Subgroup G, HasIndex (fixedPoints H X) (d H))
    (hY : ∀ H : Subgroup G, HasIndex (fixedPoints H Y) (d' H))
    (hZ : ∀ H : Subgroup G, HasIndex (fixedPoints H Z) (d'' H)) (o : FixedOrientation X d)
    (o' : FixedOrientation Y d') (o'' : FixedOrientation Z d'') (H : Subgroup G) :
    coneDegree (((o.join ι hX hY o').join ι (fun H => hasIndex_fixed_join (hX H) (hY H)) hZ o''
        H).cast (add_assoc (d H) (d' H) (d'' H)))
      (o.join ι hX (fun H => hasIndex_fixed_join (hY H) (hZ H)) (o'.join ι hY hZ o'') H)
      (assocFixed X Y Z H) = 1 :=
  coneDegree_assocFixed _ _ _ _ _ _

end General

/-! ### Orientations which are compatible with inclusions -/

section Rep

variable {G X Y Z X' Y' : Type} [Group G] [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y]
  [MulAction G Y] [TopologicalSpace Z] [MulAction G Z] [TopologicalSpace X'] [MulAction G X']
  [TopologicalSpace Y'] [MulAction G Y'] {d d' d'' : Subgroup G → ℕ} (ι : SphereGenerators.{0})

/-- The generators of an orientation, with the normalized generator for empty fixed sets. -/
def RepOrientation.all (hX : ∀ H : Subgroup G, HasIndex (fixedPoints H X) (d H))
    (o : RepOrientation X d) (H : Subgroup G) :
    ∀ n : ℕ, d H = n → ConeOrientation (fixedPoints H X) n
  | 0, h => (pullEquiv (chart (h ▸ hX H)) 0).symm.trans (ι 0)
  | n + 1, h => o.gen H n h

variable {ι}

/-- Maps between empty fixed sets have degree one. -/
theorem RepOrientation.coneDegree_all_zero (hX : ∀ H : Subgroup G, HasIndex (fixedPoints H X) (d H))
    (hY : ∀ H : Subgroup G, HasIndex (fixedPoints H Y) (d' H)) (o : RepOrientation X d)
    (o' : RepOrientation Y d') {H K : Subgroup G} (h : d H = 0) (h' : d' K = 0)
    (f : C(fixedPoints H X, fixedPoints K Y)) :
    coneDegree (o.all ι hX H 0 h) (o'.all ι hY K 0 h') f = 1 := by
  let e := chart (h ▸ hX H : HasIndex (fixedPoints H X) 0)
  let e' := chart (h' ▸ hY K : HasIndex (fixedPoints K Y) 0)
  have he : coneDegree (o.all ι hX H 0 h) (ι 0) e.toFun = 1 := coneDegree_pullEquiv e _
  have he' : coneDegree (o'.all ι hY K 0 h') (ι 0) e'.toFun = 1 := coneDegree_pullEquiv e' _
  have hc : e'.toFun.comp f = e.toFun := ContinuousMap.ext fun x => (isEmptyElim (e.toFun x).down)
  have h₁ := congrArg (coneDegree (o.all ι hX H 0 h) (ι 0)) hc
  rwa [coneDegree_comp _ (o'.all ι hY K 0 h'), he, he', one_mul] at h₁

/-- The compatibility of the generators with inclusions of fixed sets, also for empty sets. -/
theorem RepOrientation.coneDegree_all_inclusion [TopologicalSpace G] [DiscreteTopology G]
    [Finite G] (h : Geometric X d) (hX : ∀ H : Subgroup G, HasIndex (fixedPoints H X) (d H))
    (o : RepOrientation X d) {H K : Subgroup G} (hle : H ≤ K) (n : ℕ) (hH : d H = n)
    (hK : d K = n) :
    coneDegree (o.all ι hX K n hK) (o.all ι hX H n hH) (fixedInclusion X hle) = 1 := by
  cases n with
  | zero => exact o.coneDegree_all_zero hX hX o hK hH _
  | succ n => exact o.coneDegree_fixedInclusion h hle hH hK

section Join

variable [TopologicalSpace G] [DiscreteTopology G]

omit ι in
/-- The fixed sets of a homotopy representation are homotopy spheres. -/
theorem fixed_index (h : Geometric X d) (H : Subgroup G) : HasIndex (fixedPoints H X) (d H) :=
  h.spheres H (isClosed_discrete _)

variable (ι) in
/-- The generator of the join at `H`. -/
def RepOrientation.joinGen (h : Geometric X d) (h' : Geometric Y d') (o : RepOrientation X d)
    (o' : RepOrientation Y d') (H : Subgroup G) (n : ℕ) (hn : (d + d') H = n) :
    ConeOrientation (fixedPoints H (PairJoin X Y)) n :=
  ((o.all ι (fixed_index h) H (d H) rfl).fixedJoin ι (fixed_index h H) (fixed_index h' H)
    (o'.all ι (fixed_index h') H (d' H) rfl)).cast hn

/-- **The degrees of joins of maps** `X^H → X'^K` and `Y^H → Y'^K` are products, for the
orientations of the joins. -/
theorem RepOrientation.coneDegree_joinGen {e e' : Subgroup G → ℕ} (hX : Geometric X d)
    (hY : Geometric Y d') (hX' : Geometric X' e) (hY' : Geometric Y' e') (o : RepOrientation X d)
    (o' : RepOrientation Y d') (q : RepOrientation X' e) (q' : RepOrientation Y' e')
    {H K : Subgroup G} {n : ℕ} (hn : (d + d') H = n) (hn' : (e + e') K = n) (h₁ : e K = d H)
    (h₂ : e' K = d' H) (F : C(fixedPoints H (PairJoin X Y), fixedPoints K (PairJoin X' Y')))
    (f : C(fixedPoints H X, fixedPoints K X')) (g : C(fixedPoints H Y, fixedPoints K Y'))
    (hF : ∀ x, PairJoin.fixed K (F x) = map f g (PairJoin.fixed H x)) :
    coneDegree (o.joinGen ι hX hY o' H n hn) (q.joinGen ι hX' hY' q' K n hn') F =
      coneDegree (o.all ι (fixed_index hX) H (d H) rfl) (q.all ι (fixed_index hX') K (d H) h₁) f *
        coneDegree (o'.all ι (fixed_index hY) H (d' H) rfl)
          (q'.all ι (fixed_index hY') K (d' H) h₂) g := by
  have key (a b : ℕ) (ha : e K = a) (hb : e' K = b) (hab : a + b = n) :
      q.joinGen ι hX' hY' q' K n hn' = ((q.all ι (fixed_index hX') K a ha).fixedJoin ι
        (ha ▸ fixed_index hX' K) (hb ▸ fixed_index hY' K)
          (q'.all ι (fixed_index hY') K b hb)).cast hab := by
    subst ha hb
    rfl
  rw [key _ _ h₁ h₂ hn, joinGen, coneDegree_cast]
  exact coneDegree_fixedJoin _ _ _ _ _ _ _ _ F f g hF

variable [Finite G]

variable (ι) in
/-- **The orientation of a join**, for orientations which are compatible with the inclusions of
fixed sets. -/
def RepOrientation.join (h : Geometric X d) (h' : Geometric Y d') (o : RepOrientation X d)
    (o' : RepOrientation Y d') : RepOrientation (PairJoin X Y) (d + d') where
  gen H n hn := o.joinGen ι h h' o' H (n + 1) hn
  compat H K hle n hH hK _ := by
    have h₁ := h.antitone hle
    have h₂ := h'.antitone hle
    have h₃ : d H + d' H = d K + d' K := hH.trans hK.symm
    have e₁ : d H = d K := by omega
    have e₂ : d' H = d' K := by omega
    rw [RepOrientation.coneDegree_joinGen h h' h h' o o' o o' hK hH e₁ e₂ _ (fixedInclusion X hle)
      (fixedInclusion Y hle) fun x => rfl, o.coneDegree_all_inclusion h _ hle,
      o'.coneDegree_all_inclusion h' _ hle, mul_one]

/-- **The degree function of a join of maps** is the product of the degree functions. -/
theorem degreeFunction_gmap (hX : Geometric X d) (hY : Geometric Y d') (hX' : Geometric X' d)
    (hY' : Geometric Y' d') (o : RepOrientation X d) (o' : RepOrientation Y d')
    (q : RepOrientation X' d) (q' : RepOrientation Y' d') (f : GMap G X X') (g : GMap G Y Y')
    (H : Subgroup G) :
    degreeFunction (o.join ι hX hY o') (q.join ι hX' hY' q') (PairJoin.gmap f g) H =
      degreeFunction o q f H * degreeFunction o' q' g H := by
  have key {A B : Type} [TopologicalSpace A] [MulAction G A] [TopologicalSpace B] [MulAction G B]
      {e : Subgroup G → ℕ} (hA : Geometric A e) (hB : Geometric B e) (a : RepOrientation A e)
      (b : RepOrientation B e) (k : GMap G A B) (n : ℕ) (hn : e H = n) :
      coneDegree (a.all ι (fixed_index hA) H n hn) (b.all ι (fixed_index hB) H n hn)
        (fixedPointsMap k.1 k.2 H) = degreeFunction a b k H := by
    cases n with
    | zero => rw [degreeFunction_of_eq_zero _ _ _ hn, RepOrientation.coneDegree_all_zero]
    | succ n => exact (degreeFunction_eq _ _ _ hn).symm
  rcases Nat.eq_zero_or_eq_succ_pred ((d + d') H) with h | h
  · have h₁ : d H + d' H = 0 := h
    rw [degreeFunction_of_eq_zero _ _ _ h, degreeFunction_of_eq_zero _ _ _ (by omega),
      degreeFunction_of_eq_zero _ _ _ (by omega), mul_one]
  · rw [degreeFunction_eq _ _ _ h, ← key hX hX' o q f _ rfl, ← key hY hY' o' q' g _ rfl]
    exact RepOrientation.coneDegree_joinGen hX hY hX' hY' o o' q q' h h rfl rfl _ _ _ fun x => rfl

/-- Joins of coherent orientations are coherent. -/
theorem Coherent.join (hX : Geometric X d) (hY : Geometric Y d') (hX' : Geometric X' d)
    (hY' : Geometric Y' d') [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    [ContinuousConstSMul G X'] [ContinuousConstSMul G Y'] {o : RepOrientation X d}
    {o' : RepOrientation Y d'} {q : RepOrientation X' d} {q' : RepOrientation Y' d'}
    (h : Coherent o q) (h' : Coherent o' q') :
    Coherent (o.join ι hX hY o') (q.join ι hX' hY' q') := by
  intro g H K hK n hH hK'
  have key {A B : Type} [TopologicalSpace A] [MulAction G A] [TopologicalSpace B] [MulAction G B]
      [ContinuousConstSMul G A] [ContinuousConstSMul G B] {e : Subgroup G → ℕ}
      (hA : Geometric A e) (hB : Geometric B e) (a : RepOrientation A e)
      (b : RepOrientation B e) (hab : Coherent a b) (n : ℕ) (hn : e H = n) (hn' : e K = n) :
      coneDegree (a.all ι (fixed_index hA) H n hn) (a.all ι (fixed_index hA) K n hn')
          (conjTranslate A g hK : C(_, _)) =
        coneDegree (b.all ι (fixed_index hB) H n hn) (b.all ι (fixed_index hB) K n hn')
          (conjTranslate B g hK : C(_, _)) := by
    cases n with
    | zero => rw [RepOrientation.coneDegree_all_zero, RepOrientation.coneDegree_all_zero]
    | succ n => exact hab g H K hK n hn hn'
  have e₁ : d K = d H := by rw [← hK]; exact hX.dim_mapConjSubgroup g H
  have e₂ : d' K = d' H := by rw [← hK]; exact hY.dim_mapConjSubgroup g H
  have h₁ := RepOrientation.coneDegree_joinGen (ι := ι) hX hY hX hY o o' o o' hH hK' e₁ e₂
    (conjTranslate (PairJoin X Y) g hK : C(_, _)) (conjTranslate X g hK : C(_, _))
    (conjTranslate Y g hK : C(_, _)) fun x => rfl
  have h₂ := RepOrientation.coneDegree_joinGen (ι := ι) hX' hY' hX' hY' q q' q q' hH hK' e₁ e₂
    (conjTranslate (PairJoin X' Y') g hK : C(_, _)) (conjTranslate X' g hK : C(_, _))
    (conjTranslate Y' g hK : C(_, _)) fun x => rfl
  refine Eq.trans h₁ (Eq.trans ?_ h₂.symm)
  rw [key hX hX' o q h _ rfl e₁, key hY hY' o' q' h' _ rfl e₂]

end Join

end Rep

end TopComb.HomotopyRep
