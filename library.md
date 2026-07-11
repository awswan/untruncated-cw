# Library map for `proof.md`

Cubical Agda library, rooted at `cubical/Cubical/`. All paths below are relative to that root. Each entry: **name** — type — `file:line`. Items marked **NOT FOUND** have no ready-made counterpart and would need to be constructed from the listed primitives.

## Pointed types, maps, retracts

- `Pointed` — `(ℓ : Level) → Type (ℓ-suc ℓ)`, `= TypeWithStr ℓ (λ x → x)` — `Foundations/Pointed/Base.agda:17`
- `Pointed₀` — `= Pointed ℓ-zero` — `Foundations/Pointed/Base.agda:23`
- `_→∙_` (pointed map) — `(A : Pointed ℓ) (B : Pointed ℓ') → Type (ℓ-max ℓ ℓ')` — `Foundations/Pointed/Base.agda:26`
- `_≃∙_` (pointed equivalence) — `Foundations/Pointed/Base.agda:40`
- `_∙∼_` (pointed homotopy) — `Foundations/Pointed/Homotopy.agda:31`
- `isHomogeneous` — `Pointed ℓ → Type (ℓ-suc ℓ)`, `= ∀ y → Path (Pointed ℓ) (A , x) (A , y)` — `Foundations/Pointed/Homogeneous.agda:36`
- `→∙Homogeneous≡` — turns `fst f∙ ≡ fst g∙` into `f∙ ≡ g∙` when codomain is homogeneous — `Foundations/Pointed/Homogeneous.agda:41`
- `section` — `(f : A → B)(g : B → A) → Type`, `= ∀ b → f (g b) ≡ b` — `Foundations/Isomorphism.agda:27`
- `retract` — `(f : A → B)(g : B → A) → Type`, `= ∀ a → g (f a) ≡ a` — `Foundations/Isomorphism.agda:31`
- **NOT FOUND**: a packaged "pointed retract" notion (`A ⊴ B` with pointed `s`, `r`, `r ∘∙ s ∼ id`). The proof's `\trianglelefteq` must be assembled by hand from `_→∙_` plus `_∙∼_`/`retract`.

## Suspension `Σ`

- `Susp` (unpointed) — `data Susp (A : Type ℓ) : Type ℓ` with `north`, `south`, `merid : A → north ≡ south` — `HITs/Susp/Base.agda:22-25`
- `Susp∙` — `(A : Type ℓ) → Pointed ℓ`, `= Susp A , north` — `HITs/Susp/Base.agda:27-28`
- `suspFun` (functorial action on maps) — `HITs/Susp/Base.agda:32` onward
- `toSusp` — `(A : Pointed ℓ) → typ A → typ (Ω (Susp∙ (typ A)))`, `toSusp A x = merid x ∙ sym (merid (pt A))` — `HITs/Susp/Properties.agda:192-193` — this **is** $\eta_X$ (unit of the adjunction) computed on points
- `toSuspPointed` — `(A : Pointed ℓ) → A →∙ Ω (Susp∙ (typ A))` — `HITs/Susp/Properties.agda:195-197` — the pointed unit map $\eta_X$
- `fromSusp→toΩ` — adjoint-transpose helper `(ΣX →∙ Y) → X → Ω Y` — `HITs/Susp/Properties.agda:201` area

## Loop space `Ω`

- `Ω` — `Pointed ℓ → Pointed ℓ`, `Ω (_ , a) = (a ≡ a) , refl` — `Homotopy/Loopspace.agda:29-30`
- `Ω^_` (iterated loop space) — `ℕ → Pointed ℓ → Pointed ℓ` — `Homotopy/Loopspace.agda:33`
- `Ω→` — action of a pointed map on loop spaces, `(A →∙ B) → (Ω A →∙ Ω B)` — `Homotopy/Loopspace.agda:38`
- `Ω^→` — iterated version — `Homotopy/Loopspace.agda:43`
- `Ω→∘`, `Ω→∘∙` — functoriality of `Ω→` (this gives "$\Omega h$ is a loop homomorphism up to homotopy" / composition law) — `Homotopy/Loopspace.agda:49,60`
- `Ω→pres∙`, `Ω→pres∙reflrefl` — `Ω→` preserves path concatenation (loop-homomorphism property proper) — `Homotopy/Loopspace.agda:87,92`
- `EH` — Eckmann–Hilton: `∀ {A} (n : ℕ) → isComm∙ ((Ω^ (suc n)) A)` — `Homotopy/Loopspace.agda:248`
- Alternate adjunction-flavoured iterated loop space `Ω∙ : ℕ → Pointed ℓ → Pointed ℓ` (`Ω∙ 1 (X,x) = (x ≡ x), refl`) — `HITs/Susp/LoopAdjunction.agda:23-26`

## Suspension ⊣ Loop space adjunction (η, ε, adjoint transpose)

File `HITs/Susp/LoopAdjunction.agda`:
- `ΣX→∙YEquiv` — `(X→∙YEquiv analogue)` `(Susp∙ X →∙ (Y,y₀)) ≃ (Σ[y] X → (y₀ ≡ y))` — line 28
- `X→∙ΩYEquiv` — `((X,x₀) →∙ Ω∙ 1 (Y,y₀)) ≃ (Σ[y] X → (y₀ ≡ y))` — line 58-59
- `ΣΩAdjunction` — **the main adjunction equivalence** `(Susp∙ X →∙ Y) ≃ ((X,x₀) →∙ Ω∙ 1 Y)`, `= compEquiv (ΣX→∙YEquiv X Y) (invEquiv (X→∙ΩYEquiv X Y))` — line 111-112

This equivalence's underlying map is $\widehat{(-)}$ (adjoint transpose) used throughout Lemmas 3–4 and the Engine. Its interaction with `toSusp`/`toSuspPointed` (`Susp/Properties.agda:192-197`) gives $\eta$; the library does not name a separate $\epsilon_Z : \Sigma\Omega Z \to Z$ or the triangle identity directly — **NOT FOUND** as a packaged counit/triangle-identity lemma; would need to be derived from `ΣΩAdjunction` (e.g. `ε := fst (equivFun (invEquiv adjunction) idfun)`-style construction) or from the James-construction file below.
- `James/LoopSuspEquiv.agda:137` (`J≃∙ΩΣ`) proves `James X ≃∙ Ω(Σ∙ X)` via the flattening lemma and *does* go through an explicit unit/counit-style construction — closest existing analogue to the triangle identity, though the proof explicitly avoids using James.

## Pushouts and flattening

- `Pushout` — `data Pushout (f : A → B)(g : A → C) : Type ...` with `inl`, `inr`, `push : inl (f a) ≡ inr (g a)` — `HITs/Pushout/Base.agda:19-23`
- `cofib` — `(f : A → B) → Type`, `= Pushout (λ _ → tt) f` — `HITs/Pushout/Base.agda:36-37`
- `cfcod` — `(f : A → B) → B → cofib f`, `= inr` — `HITs/Pushout/Base.agda:39-40`
- `Cone` (equivalent mapping-cone HIT) — `HITs/MappingCones/Base.agda:15`
- `FlatteningLemma` module — parametrised by span `f : A → B`, `g : A → C` and a fibration `E`; main result `flatten : Σ (Pushout f g) E ≃ Pushout Σf Σg` — `HITs/Pushout/Flattening.agda:22-90` (statement at line 89). **This is exactly Known-result 1 and drives Lemma 2's proof.**

## Smash product `∧`, half-smash `⋉`

- `Smash` (datatype) — `data Smash (A : Pointed ℓ)(B : Pointed ℓ') : Type ...` with `basel`, `baser`, `proj`, `gluel`, `gluer` — `HITs/SmashProduct/Base.agda:25-30`
- `SmashPt` — pointed smash `= (Smash A B, basel)` — `HITs/SmashProduct/Base.agda:39-40`
- `_⋀_` — pushout-based smash `A ⋀ B = Pushout {A = A ⋁ B} (λ _ → tt) ⋁↪` — `HITs/SmashProduct/Base.agda:69`
- `comm` / `⋀CommIso` — smash commutativity — `HITs/SmashProduct/Base.agda:53`, `:95`
- `SmashAssocIso` / `SmashAssocEquiv∙` — smash associativity — `HITs/SmashProduct/Base.agda:837`, `:847`
- `SmashJoinIso` — `Iso (Susp (A ⋀ B)) (join (typ A)(typ B))` — `HITs/SmashProduct/Base.agda:1049` — gives $S^a\wedge S^b\simeq S^{a+b}$ combined with `join`/`Susp` sphere facts in `HITs/Sn`, `HITs/Join`
- **NOT FOUND**: half-smash `G ⋉ Y` (`cofib (g ↦ (g,y₀))`) is not a named construction anywhere in the library (checked `SmashProduct`, `Wedge`, `James`, whole-repo grep for `⋉`/`HalfSmash`). It must be built directly as `cofib {A = G} {B = G × Y} (λ g → g , y₀)` using `HITs/Pushout/Base.agda`'s `cofib`, mirroring how `_⋀_` itself is built from `Pushout`/`⋁`/`⋁↪` (`SmashProduct/Base.agda:69`).
- Related but not identical: `James` HIT (`HITs/James/Base.agda:26-39`, constructors `[]`, `_∷_`, `unit`) is a colimit-of-half-smashes construction; proof.md explicitly avoids using it, but `James/LoopSuspEquiv.agda` shows the library's idiom for this kind of flattening argument.

## Wedge `∨`, pinch/fold maps

File `HITs/Wedge/Base.agda`:
- `_⋁_` — `A ⋁ B = Pushout {A = Unit} (λ _ → ptA)(λ _ → ptB)` — line 10
- `⋁gen`, `⋁gen∙` — generalised (indexed) wedge, used to build sphere bouquets — lines 13-21
- `_⋁∙ₗ_`, `_⋁∙ᵣ_` — pointed wedges (left/right basepoint) — lines 19, 22
- `_∨→_` — unpointed pairing of two maps out of a wedge — line 26
- `∨→∙` — pointed pairing `(A →∙ C)(B →∙ C) → (A ⋁∙ₗ B →∙ C)` — line 45
- `⋁proj₁`, `⋁proj₂` — wedge projections (via `∨→` with a constant map) — lines 32, 36
- `⋁↪` — `A ⋁ B → typ A × typ B` (used inside `_⋀_`'s pushout) — line 57
- `fold⋁` — `A ⋁ A → typ A`, the **fold** map used for the co-H sum — line 63
- `id∨→∙id` — `∨→∙ idfun∙ idfun∙ ≡ (fold⋁ , refl)` — line 68 area
- **NOT FOUND**: the **pinch** map $\Sigma X \to \Sigma X \vee \Sigma X$ itself, and the co-H sum operation $f \boxplus g$ combining two maps out of a suspension via pinch+fold, are not named anywhere in `Wedge`, `Susp`, or `Homotopy/Loopspace`. They'd need to be assembled from `ΣΩAdjunction` (to move to `Ω`, multiply loops with path composition `_∙_`, then transpose back) — i.e. essentially re-deriving `Ω→pres∙`-style structure through the adjunction rather than reusing a pre-built pinch/fold combinator.
- Also **NOT FOUND**: a ready "fiber of the pinch map ≃ Σ(half-smash)" lemma (an EHP-style statement). Lemma 2 of proof.md would be proved directly via `FlatteningLemma` (`HITs/Pushout/Flattening.agda`) rather than cited from an existing EHP file; searched `Homotopy/Group/LES.agda` and repo-wide for "EHP" with no hit besides the general `ΩFibreIso` below.

## Fibers, and Ω commuting with fiber (Known result 2)

- `fiberEquiv`, `totalEquiv`, `fibrationEquiv` — general fiber/total-space equivalences — `Functions/Fibration.agda:45-46, 53-54, 66-67`
- `ΩFibreIso` — `Iso (typ (Ω (fiber (fst f) (pt B), pt A, snd f))) (fiber (Ω→ f .fst) refl)`, i.e. $\Omega\,\mathrm{fib}(f) \simeq \mathrm{fib}(\Omega f)$ — `Homotopy/Group/LES.agda:116` — this is exactly Known-result 2 / the identification used at the start of Lemma 1's proof.
- **NOT FOUND**: Lemma 1 itself (section ⟹ `Ω fib(q) ⊴ Ω E`) as a packaged retract lemma — build it from `ΩFibreIso` plus the section's naturality.

## Spheres, π_n(Sⁿ) ≅ ℤ

- `S₊` — `ℕ → Type₀`; `S₊ 0 = Bool`, `S₊ 1 = S¹`, `S₊ (suc (suc n)) = Susp (S₊ (suc n))` — `HITs/Sn/Base.agda:16-19`
- `ptSn`, `S₊∙` — basepoint and pointed sphere `S₊∙ n = S₊ n , ptSn n` — `HITs/Sn/Base.agda:26-33`
- `S¹` — `HITs/S1/Base.agda:22`; `S²` — `HITs/S2/Base.agda:6`; `S³` — `HITs/S3/Base.agda:7`
- `πₙSⁿ≅ℤ` — **`(n : ℕ) → GroupIso (πGr n (S₊∙ (suc n))) ℤGroup`** — `Homotopy/Group/PinSn.agda:182-184` — exactly Known-result 6
- `πₙ'Sⁿ≅ℤ`, `SphereSuspIso`, `SphereSuspGrIso` — supporting stability isomorphisms `π'ₙ(Sⁿ) ≅ π'ₙ₊₁(Sⁿ⁺¹)` used to build the above — `Homotopy/Group/PinSn.agda:74-88, 179`
- `ℤGroup` — `Group₀` — `Algebra/Group/Instances/Int.agda:20`

## Homotopy groups, induced maps, hLevel vanishing (Known result 7)

File `Homotopy/Group/Base.agda`:
- `π` — `π n A = ∥ typ ((Ω^ n) A) ∥₂` — line 51-52
- `π'` — `π' n A = ∥ S₊∙ n →∙ A ∥₂` (sphere-mapping-in definition) — line 53-54
- `πGr` — group structure on `π (suc n) A` — line 95
- `π'Gr` — group structure on `π' (suc n) A` — line 628
- `π'Gr≅πGr` — the two agree — line 639
- `πHom` — `(n : ℕ)(f : A →∙ B) → GroupHom (πGr n A)(πGr n B)`, i.e. $\pi_n(f)$ — line 972
- `π'∘∙Hom` — analogous induced map on `π'Gr` via post-composition `f ∘∙_` — line ~980
- `isContrΩTrunc` — `(n : ℕ) → isContr (typ ((Ω^ n)(hLevelTrunc∙ n A)))` — line 660
- `hLevΩ+` — `isOfHLevel (m+n)(typ A) → isOfHLevel n (typ ((Ω^ m) A))` — line 753 — the precise form of "if X is an n-type then $\pi_m(X)=0$ for $m>n$" (combine with `π = ∥Ω^n∥₂` and `isOfHLevel 1` ⟹ trivial set-truncation)
- `isOfHLevel` — the hLevel predicate itself — `Foundations/HLevels.agda:45-48`
- `hLevelTrunc`, `hLevelTrunc∙` — `HITs/Truncation/Base.agda:27-42`
- **NOT FOUND**: a direct "retract of pointed types induces a retract on $\pi_n$, hence a retract of groups is a direct summand" packaged lemma. `πHom`/`π'∘∙Hom` give functoriality of $\pi_n$ on pointed maps (so retracts transport formally, since $\pi_n$ is a functor: apply `πHom` to `s`, `r` and use that `GroupHom` composition matches `r∘∙s ∼ id`), but the "retract of groups ⟹ direct summand" step itself is elementary group theory not present as a named lemma in `Algebra/Group/*`.

## Sphere bouquets (context for $S^2 \vee S^2$, CW aspect)

- `SphereBouquet`, `SphereBouquet∙` — `∀ n A → SphereBouquet n A = ⋁gen A (λ a → S₊∙ n)` — `HITs/SphereBouquet/Base.agda:12-16`
- `HITs/SphereBouquet/Properties.agda` — further results relating bouquets to homotopy/CW structure (not needed directly, since the proof only uses $S^2\vee S^2$ built from two copies of `_⋁_`, but useful background for the "finite CW complex" framing).
- `Cubical/CW/Base.agda` and sibling files — general finite CW complex machinery, relevant only as broader context; not needed for the retract argument itself.

## Group exactness / kernels / images (background for "retract ⟹ direct summand")

- `GroupIso` — `Σ[e ∈ Iso G H] IsGroupHom ...` — `Algebra/Group/Morphisms.agda:54-55`
- `isInIm`, `isInKer`, `Ker`, `Im`, `isSurjective`, `isInjective` — `Algebra/Group/Morphisms.agda:76-95`
- `IsExactAt`, `Exact4` — exact-sequence machinery, only tangentially relevant — `Algebra/Group/Exact.agda:32-42, 84-93`

## Summary of gaps (things proof.md needs that the library does not provide ready-made)

1. Packaged **pointed retract** notion (`⊴`) — Foundations/Pointed has the pieces (`_→∙_`, `_∙∼_`) but no bundled definition or "retracts compose / preserved by pointed functors" lemma.
2. **Half-smash** `G ⋉ Y` — build as `cofib (λ g → g , y₀) : cofib {A = G}{B = G × Y} _`, following the pattern of `_⋀_` in `SmashProduct/Base.agda:69`.
3. **Pinch map** `ΣX → ΣX ∨ ΣX` and the **co-H sum** `f ⊞ g` of two maps out of a suspension — assemble via `ΣΩAdjunction` (`Susp/LoopAdjunction.agda:111`) plus path concatenation, or via `toSuspPointed`/`Ω→pres∙` (`Susp/Properties.agda:195`, `Loopspace.agda:87`).
4. Explicit **counit** $\epsilon_Z:\Sigma\Omega Z\to Z$ and the **triangle identity** $\epsilon_{\Sigma X}\circ\Sigma\eta_X\sim\mathrm{id}$ — derivable from `ΣΩAdjunction` but not stated in this form anywhere; closest working example is `James/LoopSuspEquiv.agda`'s `J≃∙ΩΣ`.
5. **Lemma 1** (section ⟹ `Ω fib(q) ⊴ Ω E`) and **Lemma 2** (`fib(pinch) ≃ Σ(ΩΣX ⋉ Y)`) are not literally in the library, but their two load-bearing ingredients are: `ΩFibreIso` (`Homotopy/Group/LES.agda:116`) and `FlatteningLemma` (`HITs/Pushout/Flattening.agda:22`).
6. **"Retract of groups is a direct summand"** — elementary and not separately packaged in `Algebra/Group/*`; only functoriality (`πHom`, `Algebra/Group/Morphisms.agda`) is available to transport the retract from spaces to groups.
