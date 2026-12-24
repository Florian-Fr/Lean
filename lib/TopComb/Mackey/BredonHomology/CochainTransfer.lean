module

public import TopComb.Mackey.BredonHomology.ChainTransfer
public import TopComb.Mackey.BredonHomology.Discrete

/-!
# The transfer on Bredon cochains

For a map `p : S → T` of finite `G`-sets and a Mackey functor `M`, the transfer
`p_! : C^n(S × X, S × A; M) → C^n(T × X, T × A; M)` of T. tom Dieck, *Transformation Groups*,
de Gruyter 1987, II (9.6), p. 164. A cochain `c` for `(S × X, S × A)` is determined by its values
`c(a, γ) ∈ M(V)` on the simplices given by `a : V → S` and `γ : V → Sing_n X`
(`MackeyFunctor.cochainValue`), and `(p_! c)(a, γ) = F_* c(β, γ F)` for the pullback `U` of `a` and
`p` with the projections `F : U → V` and `β : U → S` (`MackeyFunctor.cochainTransfer_value`).

The transfer is natural in the pair, functorial in the finite `G`-set, compatible with the
coboundary, and together with the maps induced by `p × id` it satisfies the axioms of a Mackey
functor.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite

namespace TopComb

universe u

variable {G : Type u} [Group G]

open GSpacePair FinGSet

namespace MackeyFunctor

variable (M : MackeyFunctor.{u, u, u} G) {S T U V W : Action FintypeCat.{u} G}
  {P Q : GSpacePair G} {n : ℕ}

/-- The group of `n`-cochains of `(X, A)` with coefficients in `M`. -/
abbrev CochainGroup (P : GSpacePair G) (n : ℕ) : Type (u + 1) :=
  (M.bredonCochains.obj (op P)).X n

variable {M}

/-- The value `c(a, γ) ∈ M(V)` of a cochain of `(S × X, S × A)` on the simplex `V → S × Sing_n X`
given by `a` and `γ`. -/
def cochainValue (a : V ⟶ S) (γ : V.V →[G] P.Simplex n) :
    M.CochainGroup (prodObj S P) n →+ M.obj V :=
  evalAt (K := ((bredonSystem G).obj (prodObj S P)).X n) (N := M.contravariantModule)
    (prodGen a γ)

theorem cochainValue_eq_zero (a : V ⟶ S) {γ : V.V →[G] P.Simplex n}
    (h : ∀ v, γ v ∈ P.simplexSub n) (c : M.CochainGroup (prodObj S P) n) :
    cochainValue a γ c = 0 := by
  let c' : ((bredonSystem G).obj (prodObj S P)).X n ⟶ M.contravariantModule := c
  exact (congrArg (c'.app (op V)) (prodGen_eq_zero a h)).trans (map_zero (c'.app (op V)).hom)

/-- The values of a cochain are compatible with the maps `f^*`. -/
theorem pull_cochainValue (f : W ⟶ V) (a : V ⟶ S) (γ : V.V →[G] P.Simplex n)
    (c : M.CochainGroup (prodObj S P) n) :
    M.pull f (cochainValue a γ c) = cochainValue (f ≫ a) (γ.comp (BurnsideCat.toHom f)) c := by
  let c' : ((bredonSystem G).obj (prodObj S P)).X n ⟶ M.contravariantModule := c
  refine (ConcreteCategory.congr_hom (c'.naturality f.op) (prodGen a γ)).symm.trans ?_
  exact congrArg (c'.app (op W)) (prodGen_map f a γ)

theorem cochainValue_map (p : S ⟶ T) (h : P ⟶ Q) (a : V ⟶ S) (γ : V.V →[G] P.Simplex n)
    (c : M.CochainGroup (prodObj T Q) n) :
    cochainValue a γ ((M.bredonCochains.map (prodMap p h).op).f n c) =
      cochainValue (a ≫ p) ((simplexMap h n).comp γ) c := by
  let c' : ((bredonSystem G).obj (prodObj T Q)).X n ⟶ M.contravariantModule := c
  exact congrArg (c'.app (op V)) (prodGen_mapPair p h a γ)

theorem cochainValue_d (a : V ⟶ S) (γ : V.V →[G] P.Simplex (n + 1))
    (c : M.CochainGroup (prodObj S P) n) :
    cochainValue a γ ((M.bredonCochains.obj (op (prodObj S P))).d n (n + 1) c) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • cochainValue a ((P.face n i).comp γ) c := by
  let c' : ((bredonSystem G).obj (prodObj S P)).X n ⟶ M.contravariantModule := c
  let ev : (((bredonSystem G).obj (prodObj S P)).X n).obj (op V) →+ M.obj V :=
    (c'.app (op V)).hom.toAddMonoidHom
  refine (congrArg ev (prodGen_d a γ)).trans ((map_sum ev _ _).trans ?_)
  exact Finset.sum_congr rfl fun i _ => map_zsmul ev _ _

theorem cochain_ext {c c' : M.CochainGroup (prodObj S P) n}
    (h : ∀ (V : Action FintypeCat.{u} G) (a : V ⟶ S) (γ : V.V →[G] P.Simplex n),
      cochainValue a γ c = cochainValue a γ c') : c = c' :=
  prodGen_natTrans_ext (N := M.contravariantModule) h

section Lift

variable (φ : ∀ V : Action FintypeCat.{u} G, (V ⟶ S) → (V.V →[G] P.Simplex n) → M.obj V)
  (h0 : ∀ V a γ, (∀ v, γ v ∈ P.simplexSub n) → φ V a γ = 0)
  (hn : ∀ {W V : Action FintypeCat.{u} G} (f : W ⟶ V) (a : V ⟶ S) (γ : V.V →[G] P.Simplex n),
    M.pull f (φ V a γ) = φ W (f ≫ a) (γ.comp (BurnsideCat.toHom f)))

/-- **A cochain of `(S × X, S × A)`** with prescribed values on the simplices `(a, γ)`. -/
def cochainMk : M.CochainGroup (prodObj S P) n :=
  systemLift (P := prodObj S P) (n := n) M.contravariantModule
    (fun V α => φ V (simplexFst α) (simplexSnd α)) (fun V _ h => h0 V _ _ fun v z => h v z)
    fun f _ => hn f _ _

theorem cochainValue_mk (a : V ⟶ S) (γ : V.V →[G] P.Simplex n) :
    cochainValue a γ (cochainMk φ h0 hn) = φ V a γ :=
  systemLift_gen (P := prodObj S P) (n := n) M.contravariantModule
    (fun V α => φ V (simplexFst α) (simplexSnd α)) (fun V _ h => h0 V _ _ fun v z => h v z)
    (fun f _ => hn f _ _) V (pairSimplex a γ)

end Lift

theorem push_cochainValue_iso {U' : Action FintypeCat.{u} G} (e : U' ≅ U) (F : U ⟶ V)
    (β : U ⟶ S) (γ : V.V →[G] P.Simplex n) (c : M.CochainGroup (prodObj S P) n) :
    M.push (e.hom ≫ F) (cochainValue (e.hom ≫ β) (γ.comp (BurnsideCat.toHom (e.hom ≫ F))) c) =
      M.push F (cochainValue β (γ.comp (BurnsideCat.toHom F)) c) := by
  have h := pull_cochainValue e.hom β (γ.comp (BurnsideCat.toHom F)) c
  refine (congrArg (M.push (e.hom ≫ F)) h.symm).trans ?_
  rw [M.push_comp_apply, M.push_pull_of_isIso]

/-- `F_* c(β, γ F)` depends only on the maps `a` and `p` of which `(F, β)` is a pullback. -/
theorem push_cochainValue_eq {U' : Action FintypeCat.{u} G} {a : V ⟶ T} {p : S ⟶ T}
    {F : U ⟶ V} {β : U ⟶ S} (h : IsPullback F β a p) {F' : U' ⟶ V} {β' : U' ⟶ S}
    (h' : IsPullback F' β' a p) (γ : V.V →[G] P.Simplex n)
    (c : M.CochainGroup (prodObj S P) n) :
    M.push F' (cochainValue β' (γ.comp (BurnsideCat.toHom F')) c) =
      M.push F (cochainValue β (γ.comp (BurnsideCat.toHom F)) c) := by
  have hF : (h'.isoIsPullback _ _ h).hom ≫ F = F' := h'.isoIsPullback_hom_fst _ _ h
  have hβ : (h'.isoIsPullback _ _ h).hom ≫ β = β' := h'.isoIsPullback_hom_snd _ _ h
  rw [← push_cochainValue_iso (h'.isoIsPullback _ _ h) F β γ c, hF, hβ]

/-- The value `F_* c(β, γ F)` of the transfer on the simplex `(a, γ)`. -/
def cochainTransferValue (p : S ⟶ T) (c : M.CochainGroup (prodObj S P) n)
    (V : Action FintypeCat.{u} G) (a : V ⟶ T) (γ : V.V →[G] P.Simplex n) : M.obj V :=
  M.push (pullback.fst a p) (cochainValue (pullback.snd a p)
    (γ.comp (BurnsideCat.toHom (pullback.fst a p))) c)

theorem cochainTransferValue_eq_zero (p : S ⟶ T) (c : M.CochainGroup (prodObj S P) n)
    (V : Action FintypeCat.{u} G) (a : V ⟶ T) (γ : V.V →[G] P.Simplex n)
    (h : ∀ v, γ v ∈ P.simplexSub n) : cochainTransferValue p c V a γ = 0 := by
  rw [cochainTransferValue, cochainValue_eq_zero _
    (γ := γ.comp (BurnsideCat.toHom (pullback.fst a p))) fun u => h _, map_zero]

/-- The Mackey axiom makes the values of the transfer a cochain. -/
theorem pull_cochainTransferValue (p : S ⟶ T) (c : M.CochainGroup (prodObj S P) n)
    (f : W ⟶ V) (a : V ⟶ T) (γ : V.V →[G] P.Simplex n) :
    M.pull f (cochainTransferValue p c V a γ) =
      cochainTransferValue p c W (f ≫ a) (γ.comp (BurnsideCat.toHom f)) := by
  have h := IsPullback.of_hasPullback a p
  have h' := IsPullback.of_hasPullback f (pullback.fst a p)
  refine (DFunLike.congr_fun (M.mackey h') _).symm.trans ?_
  refine Eq.trans ?_ (push_cochainValue_eq (IsPullback.of_hasPullback (f ≫ a) p)
    (h'.paste_vert h) (γ.comp (BurnsideCat.toHom f)) c)
  refine congrArg (M.push _) ((pull_cochainValue _ _ _ c).trans ?_)
  have hw : γ.comp (BurnsideCat.toHom (pullback.snd f (pullback.fst a p) ≫ pullback.fst a p)) =
      γ.comp (BurnsideCat.toHom (pullback.fst f (pullback.fst a p) ≫ f)) := by
    rw [pullback.condition]
  exact congrArg (fun δ => cochainValue _ δ c) hw

/-- The cochain `p_! c`. -/
def cochainTransferFun (p : S ⟶ T) (c : M.CochainGroup (prodObj S P) n) :
    M.CochainGroup (prodObj T P) n :=
  cochainMk (cochainTransferValue p c) (cochainTransferValue_eq_zero p c)
    (pull_cochainTransferValue p c)

theorem cochainValue_transferFun (p : S ⟶ T) (c : M.CochainGroup (prodObj S P) n)
    (a : V ⟶ T) (γ : V.V →[G] P.Simplex n) :
    cochainValue a γ (cochainTransferFun p c) = cochainTransferValue p c V a γ :=
  cochainValue_mk _ (cochainTransferValue_eq_zero p c) (pull_cochainTransferValue p c) a γ

variable (M) in
/-- **The transfer `p_! : C^n(S × X, S × A; M) → C^n(T × X, T × A; M)`** of a map `p : S → T` of
finite `G`-sets (tom Dieck, *Transformation Groups*, II (9.6), p. 164). -/
def cochainTransfer (p : S ⟶ T) (P : GSpacePair G) (n : ℕ) :
    M.CochainGroup (prodObj S P) n →+ M.CochainGroup (prodObj T P) n :=
  AddMonoidHom.mk' (cochainTransferFun p) fun c c' => cochain_ext fun V a γ => by
    rw [map_add, cochainValue_transferFun, cochainValue_transferFun, cochainValue_transferFun]
    simp only [cochainTransferValue, map_add]

/-- **The formula for the transfer**: `(p_! c)(a, γ) = F_* c(β, γ F)`, for each pullback square
with sides `F : U → V`, `β : U → S` over `a : V → T`, `p : S → T`. -/
theorem cochainTransfer_value {a : V ⟶ T} {p : S ⟶ T} {F : U ⟶ V} {β : U ⟶ S}
    (h : IsPullback F β a p) (γ : V.V →[G] P.Simplex n) (c : M.CochainGroup (prodObj S P) n) :
    cochainValue a γ (M.cochainTransfer p P n c) =
      M.push F (cochainValue β (γ.comp (BurnsideCat.toHom F)) c) :=
  (cochainValue_transferFun p c a γ).trans
    (push_cochainValue_eq h (IsPullback.of_hasPullback a p) γ c)

variable (M)

theorem cochainTransfer_id (S : Action FintypeCat.{u} G) (P : GSpacePair G) (n : ℕ) :
    M.cochainTransfer (𝟙 S) P n = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun c => cochain_ext fun V a γ => by
    rw [cochainTransfer_value (IsPullback.of_horiz_isIso ⟨by simp⟩ :
      IsPullback (𝟙 V) a a (𝟙 S)), M.push_id_apply]
    rfl

theorem cochainTransfer_comp (p : S ⟶ T) (q : T ⟶ U) (P : GSpacePair G) (n : ℕ) :
    M.cochainTransfer (p ≫ q) P n = (M.cochainTransfer q P n).comp (M.cochainTransfer p P n) :=
  AddMonoidHom.ext fun c => cochain_ext fun V a γ => by
    have h := IsPullback.of_hasPullback a q
    have h' := IsPullback.of_hasPullback (pullback.snd a q) p
    rw [AddMonoidHom.comp_apply, cochainTransfer_value h, cochainTransfer_value h',
      cochainTransfer_value (h'.paste_horiz h), M.push_comp_apply]
    rfl

/-- The transfer is natural in the pair of `G`-spaces. -/
theorem cochainTransfer_natural (p : S ⟶ T) (h : P ⟶ Q) (n : ℕ)
    (c : M.CochainGroup (prodObj S Q) n) :
    M.cochainTransfer p P n ((M.bredonCochains.map (prodMap (𝟙 S) h).op).f n c) =
      (M.bredonCochains.map (prodMap (𝟙 T) h).op).f n (M.cochainTransfer p Q n c) :=
  cochain_ext fun V a γ => by
    have hp := IsPullback.of_hasPullback a p
    rw [cochainTransfer_value hp, cochainValue_map, cochainValue_map, Category.comp_id,
      Category.comp_id, cochainTransfer_value hp]
    rfl

/-- The transfer commutes with the coboundary. -/
theorem cochainTransfer_d (p : S ⟶ T) (P : GSpacePair G) (n : ℕ)
    (c : M.CochainGroup (prodObj S P) n) :
    (M.bredonCochains.obj (op (prodObj T P))).d n (n + 1) (M.cochainTransfer p P n c) =
      M.cochainTransfer p P (n + 1) ((M.bredonCochains.obj (op (prodObj S P))).d n (n + 1) c) :=
  cochain_ext fun V a γ => by
    have hp := IsPullback.of_hasPullback a p
    rw [cochainTransfer_value hp, cochainValue_d, cochainValue_d, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cochainTransfer_value hp, map_zsmul]
    rfl

/-- **The Mackey axiom on cochains**: `F_! H^* = h^* f_!` for a pullback square. -/
theorem cochainTransfer_mackey {F : U ⟶ S} {H : U ⟶ T} {h : S ⟶ V} {f : T ⟶ V}
    (hp : IsPullback F H h f) (P : GSpacePair G) (n : ℕ)
    (c : M.CochainGroup (prodObj T P) n) :
    M.cochainTransfer F P n ((M.bredonCochains.map (prodMap H (𝟙 P)).op).f n c) =
      (M.bredonCochains.map (prodMap h (𝟙 P)).op).f n (M.cochainTransfer f P n c) :=
  cochain_ext fun Z a γ => by
    have hq := IsPullback.of_hasPullback a F
    rw [cochainTransfer_value hq, cochainValue_map, cochainValue_map,
      cochainTransfer_value (hq.paste_vert hp)]
    rfl

/-- `i^* i_! = id` for an injective map `i`. -/
theorem map_cochainTransfer_of_mono (i : S ⟶ T) [Mono i] (P : GSpacePair G) (n : ℕ)
    (c : M.CochainGroup (prodObj S P) n) :
    (M.bredonCochains.map (prodMap i (𝟙 P)).op).f n (M.cochainTransfer i P n c) = c := by
  rw [← M.cochainTransfer_mackey (IsKernelPair.id_of_mono i), M.cochainTransfer_id]
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (M.bredonCochains.map_id (op (prodObj S P))) n) c

/-- The cochain groups of an empty product vanish. -/
theorem cochain_eq_zero_of_isEmpty [IsEmpty S.V] (c : M.CochainGroup (prodObj S P) n) : c = 0 :=
  cochain_ext fun V a γ => by
    have : IsEmpty V.V := ⟨fun v => isEmptyElim (BurnsideCat.toHom a v)⟩
    have := M.subsingleton_of_isEmpty V
    exact Subsingleton.elim _ _

/-- `j^* i_! = 0` for maps with disjoint images. -/
theorem map_cochainTransfer_of_disjoint (i : S ⟶ V) (j : T ⟶ V)
    (hij : ∀ s t, BurnsideCat.toHom i s ≠ BurnsideCat.toHom j t) (P : GSpacePair G) (n : ℕ)
    (c : M.CochainGroup (prodObj S P) n) :
    (M.bredonCochains.map (prodMap j (𝟙 P)).op).f n (M.cochainTransfer i P n c) = 0 := by
  have hp := IsPullback.of_hasPullback j i
  have : IsEmpty (pullback j i).V :=
    ⟨fun z => hij _ _ ((isPullback_iff_concrete hp).1 z).symm⟩
  rw [← M.cochainTransfer_mackey hp,
    M.cochain_eq_zero_of_isEmpty ((M.bredonCochains.map (prodMap _ (𝟙 P)).op).f n c), map_zero]

/-- `i_! i^* + j_! j^* = id` for a decomposition of a finite `G`-set by `i` and `j`. -/
theorem cochainTransfer_map_add (i : S ⟶ V) (j : T ⟶ V)
    (hi : Function.Injective (BurnsideCat.toHom i)) (hj : Function.Injective (BurnsideCat.toHom j))
    (hc : IsCompl (Set.range (BurnsideCat.toHom i)) (Set.range (BurnsideCat.toHom j)))
    (P : GSpacePair G) (n : ℕ) (c : M.CochainGroup (prodObj V P) n) :
    M.cochainTransfer i P n ((M.bredonCochains.map (prodMap i (𝟙 P)).op).f n c) +
      M.cochainTransfer j P n ((M.bredonCochains.map (prodMap j (𝟙 P)).op).f n c) = c :=
  cochain_ext fun Z a γ => by
    have key : ∀ {S' : Action FintypeCat.{u} G} (k : S' ⟶ V),
        cochainValue a γ (M.cochainTransfer k P n
          ((M.bredonCochains.map (prodMap k (𝟙 P)).op).f n c)) =
            M.push (pullback.fst a k) (M.pull (pullback.fst a k) (cochainValue a γ c)) :=
      fun k => by
        have hq := IsPullback.of_hasPullback a k
        rw [cochainTransfer_value hq, cochainValue_map, ← hq.w, pull_cochainValue]
        rfl
    rw [map_add, key i, key j]
    exact (M.eq_push_pull_pullback_add i j hi hj hc a _).symm

end MackeyFunctor

end TopComb
