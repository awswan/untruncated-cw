# Formalisation plan: `S² ∨ S²` is not `n`-truncated (Cubical Agda)

Companion to `proof.md` (the mathematical argument) and `library.md` (map of the
cubical library). This document fixes the overall architecture: the formal target
statements, the key design decisions, the module decomposition, the dependency
order, and the risk register.

## 1. Target statements

Everything concrete lives in `Type₀`; the reusable lemmas stay universe-polymorphic.
Write `W := S₊∙ 2 ⋁∙ₗ S₊∙ 2`.

Main theorem (the headline):

```
notTruncated : (n : ℕ) → ¬ isOfHLevel n (typ W)
```

Proved via two intermediate results, which are worth stating as named theorems in
their own right:

```
-- the Claim of proof.md (m = 2 + k throughout, so all sphere arithmetic is definitional)
loopRetract : (k : ℕ) → Ω (S₊∙ 2 ⋁∙ₗ S₊∙ (2 + k)) ⊴ Ω W

-- composed with the wedge-pinch retract Ω Sᵐ ⊴ Ω (S² ∨ Sᵐ)
sphereRetract : (k : ℕ) → Ω (S₊∙ (2 + k)) ⊴ Ω W
```

Optional corollary (not on the critical path, see §3.6): `π_m(W)` has a `ℤ`
retract/summand as groups.

## 2. Key design decisions

### 2.1 A packaged pointed-retract record `_⊴_`

The library has no bundled retract notion (library.md gap 1). Define:

```
record _⊴_ (A : Pointed ℓ) (B : Pointed ℓ') : Type _ where
  field
    sec : A →∙ B
    ret : B →∙ A
    isRetract : ret ∘∙ sec ≡ idfun∙ A     -- as a path of pointed maps
```

Using a *path* of pointed maps (rather than an unpointed homotopy) makes
transitivity and functor-preservation proofs compositional. Provide smart
constructors from weaker data:

- from an unpointed homotopy `∀ a → fst ret (fst sec a) ≡ a` **when `A` is
  homogeneous** (via `→∙Homogeneous≡`) — this covers every use where `A` is a
  loop space;
- from a pointed homotopy `_∙∼_` in general (via the equivalence between
  pointed homotopies and paths of pointed maps);
- from a pointed equivalence, both ways: `≃∙→⊴ : A ≃∙ B → A ⊴ B` and `A ⊴ B ← B ≃∙ A`.

Plus the composition kit used constantly downstream:

```
⊴-refl, ⊴-trans, and mixed compositions with ≃∙ on either side
```

### 2.2 Retracts only ever cross equivalences — no naturality needed

Every "known result 5"-style equivalence (`A ⋀ S¹ ≃ ΣA`, wedge symmetry,
`G ⋉ ΣY ≃ Σ(G ⋉ Y)`, the flattening identification) is used *only* to transport a
retract from one type to an equivalent one. Transporting a retract across a pointed
equivalence needs no naturality or coherence whatsoever. This is the single biggest
simplification lever: we never prove any square commutes between two equivalences.

### 2.3 Specialise the Engine at `Y := S¹`

proof.md states the Engine for all pointed `X, Y`, and its step 1 needs the
interchange `Σ(X ⋀ Y) ≃ (ΣX) ⋀ Y` for general `X, Y` — not in the library.
But the induction only ever instantiates `Y := S¹`. Specialising:

```
engine : (X : Pointed₀) → Ω (S₊∙ 2 ⋁∙ₗ Susp∙ (Susp (typ X))) ⊴ Ω (Susp∙ (typ X) ⋁∙ₗ S₊∙ 2)
```

the chain becomes (writing `G := Ω (Susp∙ (typ X))`):

1. `ΣX ⊴ ΣG` (Lemma 4, triangle identity), then apply the `Susp` functor:
   `ΣΣX ⊴ ΣΣG`.
2. `ΣΣG ≃∙ Σ(G ⋀ S¹)` — the **only** smash fact needed, namely
   `A ⋀ S¹ ≃∙ Susp∙ A` for a general pointed `A` (applied at `A = G`, then suspended).
3. Apply the wedge functor `S² ⋁ −`: `S² ∨ ΣΣX ⊴ S² ∨ Σ(G ⋀ S¹)`.
4. Lemma 3 at `Y = S¹`: `ΣS¹ ∨ Σ(G ⋀ S¹) ⊴ Σ(G ⋉ S¹)`, and `ΣS¹ = S²`
   definitionally. Compose: `S² ∨ ΣΣX ⊴ Σ(G ⋉ S¹)`.
5. Apply `Ω`; then Lemma 2 (`Ω Σ(G ⋉ S¹) ≃∙ Ω fib(pinch)`) and Lemma 1
   (pinch has section `ι₁`): `Ω fib(pinch) ⊴ Ω (ΣX ∨ S²)`.

In the induction `X := S₊∙ (1 + k)`, so `ΣX = S₊ (2+k)` and `ΣΣX = S₊ (3+k)`
**definitionally** — no `Sᵃ ⋀ Sᵇ ≃ Sᵃ⁺ᵇ`, no join, no sphere bookkeeping at all.

Lemmas 1–4 themselves are stated in full generality (they are no harder that way
and independently valuable); only the Engine and the interchange are specialised.
A general Engine via `Σ(X⋀Y) ≃ (ΣX)⋀Y` (derivable from `SmashAssocIso` +
`A⋀S¹ ≃ ΣA`, no coherence needed by §2.2) is a nice-to-have extension, not on the
critical path.

### 2.4 A self-contained, computation-friendly Σ ⊣ Ω adjunction

Do **not** route through `ΣΩAdjunction` (`HITs/Susp/LoopAdjunction.agda`) — its underlying map
is built from two Σ-type equivalences and computes poorly. Instead define the four
players directly on the HITs and prove the laws by suspension elimination:

- unit `η := toSuspPointed` (already in the library, `Susp/Properties.agda:195`);
- transpose `hat f := Ω→ f ∘∙ η : (Susp∙ A →∙ B) → (A →∙ Ω B)` — defining it
  through `Ω→` means `Ω→pres∙`, `Ω→∘∙` apply to it for free;
- inverse transpose `fromΩ h : Susp∙ A →∙ B` by `north ↦ pt`, `south ↦ pt`,
  `merid a ↦ h a`;
- counit `ε := fromΩ (idfun∙ (Ω Z)) : Susp∙ (typ (Ω Z)) →∙ Z`.

Laws to prove (each a suspension-elimination + `∙∙`-algebra argument):

- **β**: `hat (fromΩ h) ∙∼ h` — the workhorse for computing with the difference
  map and the co-H sum in Lemma 3;
- **η-law**: `fromΩ (hat f) ∙∼ f` — together with β this makes `hat` an
  equivalence, giving the *transposition equality principle* (§2.5);
- **triangle** (= Lemma 4): `ε ∘∙ suspFun∙ η ∙∼ idfun∙ (Susp∙ X)`, packaged as
  `ΣX ⊴ Σ(Ω ΣX)`;
- naturality on both sides: `hat (h ∘∙ f) ∙∼ Ω→ h ∘∙ hat f` and
  `hat (f ∘∙ suspFun∙ u) ∙∼ hat f ∘∙ u`.

Co-H sum, defined through `fromΩ` so that its transpose is definitionally a
pointwise path product:

```
_⊞_ : (Susp∙ A →∙ B) → (Susp∙ A →∙ B) → (Susp∙ A →∙ B)
f ⊞ g = fromΩ (λ a → hat f a ∙ hat g a)      -- (pointed-ified)
-- law: hat (f ⊞ g) ∙∼ (pointwise ∙) — an instance of β
```

### 2.5 Equality-proving strategy (the proof-engineering core)

All the delicate homotopies in Lemmas 1 and 3 are proved with three principles,
applied outside-in:

1. **Maps out of a wedge**: `f ∘∙ ι₁ ∙∼ g ∘∙ ι₁` and `f ∘∙ ι₂ ∙∼ g ∘∙ ι₂` imply
   `f ∙∼ g`, for pointed `f g : A ⋁∙ₗ B →∙ C`. Needs a genuine pushout-elimination
   proof with one coherence cell (the codomain — a wedge in our application — is
   not homogeneous, so the homogeneity shortcut is unavailable). Check
   `HITs/Wedge/Properties.agda` for an existing version first.
2. **Maps out of a suspension**: `hat f ≡ hat g → f ≡ g`, i.e. injectivity of the
   transpose, which is free once β + η-law make `hat` an equivalence. This is how
   "check adjointly" in proof.md's Lemma 3 is realised.
3. **Maps into a loop space**: loop spaces are homogeneous, so
   `→∙Homogeneous≡` reduces pointed-map equality to unpointed `funExt`. After
   steps 1–2 every remaining check lands here.

So: wedge-split, transpose, then work unpointed in `Ω` — no hand-crafted pointed
homotopy coherence anywhere else.

### 2.6 No group theory in the endgame

proof.md finishes with "retract of groups ⇒ direct summand". For the
contradiction, much less suffices:

- a retract of **sets** is an injection: from `sphereRetract`, applying the
  `Ω^(m−1)` and `∥−∥₂` functors gives maps `π_m(Sᵐ) → π_m(W) → π_m(Sᵐ)`
  composing to the identity, hence the first is injective;
- `π_m(Sᵐ)` has two distinct elements: transport `0 ≠ 1` along `πₙSⁿ≅ℤ`
  (`Homotopy/Group/PinSn.agda:182`);
- if `W` were an `n`-type then `π_m(W)` is a proposition for `m` big enough
  (`hLevΩ+`, `Homotopy/Group/Base.agda:753`, plus `∥−∥₂` of a prop is a prop),
  so the injection forces the two distinct elements together. Contradiction.

`πHom`, `GroupHom` composition laws, and summand-splitting are all avoided. The
group-level statement "`ℤ` is a retract of `π_m(W)`" can be added later as an
optional corollary module.

### 2.7 Basepoint discipline

Fix once and for all: suspensions pointed at `north`; wedges at `inl (pt A)`
(`⋁∙ₗ`); `cofib`/`⋉` pointed at `inl tt`; the smash `_⋀_` (pushout version, since
the assoc/comm infrastructure targets it) at `inl tt`. Every equivalence produced
by flattening or HIT recursion must be upgraded to a *pointed* equivalence — each
module's statement should already demand `≃∙`/`⊴` so the pointing work cannot be
deferred.

## 3. Module decomposition

All new code under `src/Untruncated/`, one theorem-cluster per file. Arrows =
imports.

```
                      Retract ────────────────────┐
                         │                        │
        ┌────────────────┼──────────────┐         │
        ▼                ▼              ▼         │
   Adjunction       WedgeTools      HalfSmash     │
        │                │              │         │
        │  ┌─────────────┼───────┬──────┤         │
        ▼  ▼             ▼       ▼      ▼         ▼
      Splitting     PinchFiber  SectionFiber   SmashS1
        │                │           │            │
        └───────┬────────┴─────┬─────┘            │
                ▼              ▼                  │
              Engine ◄────────────────────────────┘
                │
                ▼
            Induction ──► Main
```

### 3.1 `Untruncated.Retract`

The `_⊴_` record, smart constructors, composition kit (§2.1), and functor
preservation:

| lemma | tool | notes |
|---|---|---|
| `Ω⊴ : A ⊴ B → Ω A ⊴ Ω B` | `Ω→`, `Ω→∘∙`, `Ω→` of `idfun∙` | check for an existing `Ω→id`; tiny if missing |
| `Susp⊴ : A ⊴ B → Susp∙ A ⊴ Susp∙ B` | `suspFun` + pointed wrapper | needs `suspFun` functoriality (`suspFunComp`/`suspFunIdFun` — check `Susp/Properties`) |
| `⋁⊴ : B ⊴ B' → (A ⋁∙ₗ B) ⊴ (A ⋁∙ₗ B')` | wedge functor from `WedgeTools` | can live in `WedgeTools` instead to avoid an import cycle |
| set-level: `sec` injective | one-liner | used only in `Main` |

Difficulty: **low**, but everything depends on it — get the interface right first.

### 3.2 `Untruncated.Adjunction`

η, `fromΩ`, `hat`, ε, laws β / η-law / naturality / triangle, co-H sum `⊞` and its
transpose law; the transposition equality principle; Lemma 4 as
`triangle⊴ : Susp∙ (typ X) ⊴ Susp∙ (typ (Ω (Susp∙ (typ X))))`. All per §2.4.
Library inputs: `toSusp(Pointed)`, `Ω→`, `Ω→pres∙`, `Ω→∘∙`.

Difficulty: **medium**. Mechanical suspension eliminations with `∙∙` bookkeeping;
β and the triangle are the two real computations.

### 3.3 `Untruncated.WedgeTools`

- pointed inclusions `ι₁ ι₂`; `pinch : Σ X ⋁∙ₗ Σ Y →∙ Σ X` as `∨→∙ idfun∙ const∙`;
  `pinch ∘∙ ι₁ ≡ id` (the section, essentially `refl`-level);
- pinch onto the *second* summand likewise (used in `Main` for `Ω Sᵐ ⊴ Ω(S²∨Sᵐ)`);
- wedge symmetry `⋁comm : (A ⋁∙ₗ B) ≃∙ (B ⋁∙ₗ A)` (pushout symmetry; check the
  library first);
- wedge functor `⋁→ : (B →∙ B') → (A ⋁∙ₗ B →∙ A ⋁∙ₗ B')` and `⋁⊴`;
- the wedge equality principle of §2.5(1).

Difficulty: **low–medium** (the equality principle's coherence cell is the only
subtle point).

### 3.4 `Untruncated.HalfSmash`

- `_⋉_ : Pointed ℓ → Pointed ℓ' → Pointed _` as `cofib (λ g → g , pt Y)`,
  pointed at `inl tt`;
- `pr : G ⋉ Y →∙ Y` (project), `σ₀ : Y →∙ G ⋉ Y` (`y ↦ inr (pt G , y)`),
  `c : G ⋉ Y →∙ G ⋀ Y` (cofibre-to-smash quotient, by pushout recursion);
- the path `inl tt ≡ inr (g , pt Y)` (from `push g`) — used repeatedly in
  `Splitting`;
- **interchange**: `(G ⋉ Susp∙ Y) ≃∙ Susp∙ (typ (G ⋉ Y))`. Strategy: check for a
  3×3 / pushout-commutation lemma in `HITs/Pushout/*` first; otherwise a direct
  two-way HIT recursion with round-trip proofs (both sides have small cell
  structures: points `G × Susp Y` + collapse cell vs. two poles + meridians over
  a cofibre). This is one of the two fiddliest constructions — see risk register.

Difficulty: **medium–high** (the interchange).

### 3.5 The four proof-step modules

**`Untruncated.SmashS1`** — `⋀S¹≃Susp : (A ⋀∙ S₊∙ 1) ≃∙ Susp∙ (typ A)` for
arbitrary pointed `A`. First grep the library (`Sn/Multiplication.agda`,
`SmashProduct/*`) — some form of smash-with-`S¹` or `Susp = S¹⋀−` may exist. If
not: direct HIT iso (`S¹` has one point and one loop, so the smash has one
meridian-worth of cells; standard but fiddly `gluel`/`gluer` bookkeeping).
Difficulty: **medium**, fully isolated from everything else.

**`Untruncated.SectionFiber`** (Lemma 1) — for `q : E →∙ Z` with pointed section
`σ` (i.e. `q ∘∙ σ ≡ id`): `Ω (fib∙ q) ⊴ Ω E`. Ingredients: `ΩFibreIso`
(`Homotopy/Group/LES.agda:116`) to identify `Ω fib(q) ≃ fib(Ω→ q) refl`; section =
`Ω→` of the fibre inclusion; retraction `ω ↦ (ω ∙ sym (Ω→ σ (Ω→ q ω)) , w_ω)`
with `w_ω` built from `Ω→` of `q ∘∙ σ ≡ id`. The `r ∘ s ∼ id` check is loop
algebra in a homogeneous type, so §2.5(3) applies. Difficulty: **medium** —
self-contained path algebra; watch the direction conventions of `ΩFibreIso`.

**`Untruncated.PinchFiber`** (Lemma 2) — `fib∙ (pinch) ≃∙ (Ω (Susp∙ X) ⋉ Susp∙ Y)`,
then compose with the `HalfSmash` interchange to get `≃∙ Susp∙ (typ (Ω Σ X ⋉ Y))`.
Plan: instantiate `FlatteningLemma` (`HITs/Pushout/Flattening.agda:22`) on the
wedge's defining span (`Unit → ΣX`, `Unit → ΣY`) with the family
`E w := pinch w ≡ north`:

- over `ΣX` the family is `x ≡ north` with contractible total space (singleton —
  mind the path direction);
- over `ΣY` it is constant at `Ω Σ X`, total space `Σ Y × Ω Σ X`;
- flattening yields `fib(pinch) ≃ Pushout (contractible ← ΩΣX → ΣY × ΩΣX)`;
  collapse the contractible vertex (small lemma: pushout along a map into a
  contractible type ≃ cofibre — check `Pushout/Properties` first) and flip the
  product to land exactly on `⋉`'s cofibre. Finish by pointing the composite.

Difficulty: **medium-high** — no hard mathematics, but the largest pile of
equivalence bookkeeping and basepoint tracking in the development.

**`Untruncated.Splitting`** (Lemma 3) — for all pointed `G, Y`:
`(Susp∙ Y ⋁∙ₗ Susp∙ (G ⋀ Y)) ⊴ Susp∙ (typ (G ⋉ Y))`.

- retraction `r' := (ι₁ ∘∙ suspFun∙ pr) ⊞ (ι₂ ∘∙ suspFun∙ c)`;
- difference map `d : G ⋀ Y →∙ Ω (Susp∙ (G ⋉ Y))`,
  `d (g , y) := sym (η [pt , y]) ∙ η [g , y]`, by smash (pushout) recursion — the
  `gluel`/`gluer` cases are exactly proof.md's "canonically constant on `G ∨ Y`"
  argument, using the `push` paths from `HalfSmash` and `lCancel`;
- section `s' := ∨→∙ (suspFun∙ σ₀) (fromΩ d)`;
- `r' ∘∙ s' ≡ id` via §2.5: wedge-split, then each summand transposed with β,
  the `hat`-naturality laws, `Ω→pres∙`, and the smash basepoint paths
  (`(pt , y) ∼ pt` in `G ⋀ Y`).

Difficulty: **high** — the dense path-algebra heart of the whole proof. Budget the
most iteration time here.

### 3.6 Assembly modules

**`Untruncated.Engine`** — the specialised Engine of §2.3, a pure composition of
`triangle⊴` (suspended), `⋀S¹≃Susp`, `⋁⊴`, `Splitting`, `Ω⊴`, `PinchFiber`,
`SectionFiber` (applied to `pinch` with section `ι₁`). No new mathematics.
Difficulty: **low**, assuming the interfaces line up — which is exactly what this
module tests; expect interface friction, not proof difficulty.

**`Untruncated.Induction`** — `loopRetract : (k : ℕ) → Ω (S₊∙ 2 ⋁∙ₗ S₊∙ (2+k)) ⊴ Ω W`
by induction on `k`: base = `⊴-refl`; step = `engine (S₊∙ (1+k))` composed with
wedge symmetry (`Ω` of `⋁comm`) and the inductive hypothesis. All sphere
equalities definitional by the `2 + k` indexing. Difficulty: **low**.

**`Untruncated.Main`** — endgame per §2.6:

1. `Ω (S₊∙ (2+k)) ⊴ Ω (S₊∙ 2 ⋁∙ₗ S₊∙ (2+k))` via `ι₂` / second-summand pinch;
   compose to `sphereRetract`.
2. Apply `Ω^(1+k)`-preservation of `⊴` and `∥−∥₂` to get a set-retract
   `π_m(Sᵐ) ⊴ π_m(W)`, `m = 2+k`. Needs the small commutation
   `(Ω^ n) (Ω A) ≡ Ω ((Ω^ n) A)` to line up with `π`'s definition — check
   `Homotopy/Loopspace.agda` for an existing flip lemma; 5-line induction if
   absent.
3. Two distinct elements of `π_m(Sᵐ)` from `πₙSⁿ≅ℤ` + `0 ≠ 1` in `ℤ`.
4. From `isOfHLevel n (typ W)`: raise `n` with `isOfHLevelPlus` to reach
   `isOfHLevel (m+1)` for `m := max-ish(n, 2)` (in practice: choose `k` with
   `2+k ≥ n`), then `hLevΩ+` with target level 1 gives `isProp (Ω^ m W)`, hence
   `isProp (π_m W)`, and the injection from step 2 gives the contradiction.
   The ℕ/hLevel offset bookkeeping (`isOfHLevel n` vs "`n`-type", `π (suc n)` vs
   `πGr n`) is the only trap here.

Difficulty: **low–medium** (arithmetic offsets, no real mathematics).

Optional **`Untruncated.Summand`**: the group-level `ℤ`-retract statement via
`πHom` and `Ω^→` functoriality — deferred until the main theorem is done.

## 4. Build order

Phase 0 — **setup**: `untruncated-cw.agda-lib` depending on the `cubical` library
(symlinked at `./cubical`), `src/` directory, an `Untruncated/Everything.agda`
that imports all modules, and a first smoke-test file importing the key library
modules (`Flattening`, `LES`, `PinSn`, `LoopAdjunction`) to confirm they load.

Phase 1 — **foundations** (sequential): `Retract` → `WedgeTools`, `Adjunction`.
Get `_⊴_`'s interface stable before anything else; everything downstream quotes it.

Phase 2 — **independent workhorses** (parallelisable, any order):
`HalfSmash`, `SmashS1`, `SectionFiber`, `PinchFiber`. None imports another
(PinchFiber uses HalfSmash's *definition* and interchange, so schedule HalfSmash's
definition early even if its interchange proof lags).

Phase 3 — **the hard lemma**: `Splitting`.

Phase 4 — **assembly**: `Engine` → `Induction` → `Main`. Cheap, but expect to
iterate on Phase 1–3 interfaces (pointedness, argument order, implicit-argument
ergonomics) when composing.

A useful de-risking trick for Phase 4: write `Engine`/`Induction`/`Main` *first*
with the Phase 2–3 lemmas as module parameters or `postulate`s, typecheck the
skeleton end-to-end, then discharge the postulates. This surfaces interface
mismatches (basepoints, `≃∙` vs `⊴`, sphere indexing) before the expensive proofs
are written against the wrong statements.

## 5. Risk register

| risk | severity | mitigation |
|---|---|---|
| `Splitting` path algebra blows up (nested `∙∙`, transport in HIT recursions) | high | §2.5 discipline: never compare maps directly, always wedge-split → transpose → homogeneous. Keep `d` and each summand check as separate named lemmas. |
| `HalfSmash` interchange `G ⋉ ΣY ≃ Σ(G ⋉ Y)` by hand | medium-high | search for 3×3/pushout-commutation infrastructure first; if by hand, prove the two round-trips by HIT elimination with `cong`-heavy but shallow cells. |
| `PinchFiber` flattening: matching `FlatteningLemma`'s exact interface + basepoint pointing of the composite | medium | write the target pointed equivalence's statement first; build the unpointed equivalence as a chain of named `≃` steps; point it once at the end. |
| `⋀S¹≃Susp` missing from library | medium | isolated module; direct iso is standard; check `Sn/Multiplication.agda` and `SmashProduct` for existing forms before proving. |
| hLevel/π index offsets in `Main` (`isOfHLevel` vs `n`-type, `πGr n` = `π (suc n)`) | medium | fix `m = 2 + k` indexing everywhere; state `Main`'s intermediate lemmas with explicit `2 + k` and let `notTruncated` do the single `n ≤ 2+k` weakening. |
| `_⊴_` interface churn late in the game | medium | Phase 4 skeleton-with-postulates early (see §4). |
| `ΩFibreIso` direction/orientation mismatches in `SectionFiber` | low | small; settle by experiment at the start of that module. |

## 6. Library facts to verify early (grep before proving)

Each of these may already exist; five minutes of searching can save a day:

1. `suspFun` functoriality (`suspFunComp`, `suspFunIdFun`?) and a pointed
   `suspFun∙` — `HITs/Susp/Properties.agda`.
2. Wedge symmetry `⋁comm`, wedge functorial action, and any wedge equality
   principle (`⋁→Homogeneous≡`?) — `HITs/Wedge/Properties.agda`.
3. Anything smash-vs-suspension: `A ⋀ S¹`, `Susp (A ⋀ B)`, `S¹ ⋀ A` —
   `HITs/Sn/Multiplication.agda`, `HITs/SmashProduct/*`.
4. Pushout utilities: collapse-contractible-vertex, 3×3 or pushout-of-pushouts —
   `HITs/Pushout/Properties.agda` and siblings.
5. Loop-space flip `(Ω^ n)(Ω A) ≡ Ω((Ω^ n) A)` — `Homotopy/Loopspace.agda`.
6. `Ω→` of the identity, `Ω→` preserving `sym` — `Homotopy/Loopspace.agda`.
7. `∥−∥₂` of a proposition is a proposition — `HITs/SetTruncation`.

Findings should be folded back into this document (replace "to construct" with the
library name) before the corresponding phase starts.

## 7. Implementation notes (post-completion)

The formalisation is **complete**: `Untruncated.Main.notTruncated : (n : ℕ) → ¬ isOfHLevel n (S₊∙ 2 ⋁ S₊∙ 2)`, all under `--safe --cubical`. Deviations from the plan above, and findings:

- **§2.4 Adjunction**: the library already has the computation-friendly transposes
  and both round-trip laws — `toΩ→fromSusp`, `fromSusp→toΩ`, `ΩSuspAdjointIso`
  (`HITs/Susp/Properties.agda:201-236`), so `Untruncated.Adjunction` is a thin
  wrapper adding ε, the triangle identity, `⊞`, and the naturality laws
  (`hatNat`, `hatNatDom`, `hatSuspFun`). `hat f ≐ Ω→ f ∘ η` and
  `Ω→ f (sym p) ≐ sym (Ω→ f p)` hold definitionally, which keeps `Splitting` short.
- **§2.5(1) wedge equality principle**: proved via the universal property
  (`∨→∙η : ∨→∙ (h ∘∙ ι₁) (h ∘∙ ι₂) ≡ h`) rather than a direct pushout elimination.
- **§3.4 interchange**: done with the library's `3x3-span` lemma
  (grid rows `1 ← G → G×Y` etc.); choosing the `inl`-embeddings as the
  `pushoutIso` equivalences makes every coherence square `refl`.
- **§3.5 `SectionFiber` (Lemma 1) — major simplification**: stated for a *strict*
  fibration `fst : Σ Z P → Z` with a *strict* section `s : ∀ z → P z`
  (retraction `ℓ ↦ sym (fromPathP (s ∘ ζ)) ∙ fromPathP π`; the retract equation is
  three lines). The general pointed version is never needed: the pinch (defined
  *strictly*, constant on the push cell, in `PinchFiber`) satisfies
  `pinch₀ (inl a) ≐ a` judgmentally, and `totalEquiv∙` converts the wedge to the
  total space of the fibre family. This avoids the hard coherence square entirely.
- **§3.5 `PinchFiber` (Lemma 2)**: proved in full generality
  `fib (pinch : A ∨ B → A) ≃∙ Ω A ⋉ B` (no suspensions needed anywhere in its
  proof). The strict pinch makes the flattening family match up to `uaIdEquiv`,
  and the basepoint tracks through to `inl tt` definitionally (`snd = refl`).
- **§3.5 `SmashS1`**: assembled from `⋀CommIso`, `S¹≃SuspBool`,
  `SuspSmashCommIso` (`SmashProduct/Base.agda:1151`) and the smash unit
  `⋀lIdIso` (`SmashProduct/SymmetricMonoidal.agda:231`); stated for
  `A : Pointed₀` (the unit infrastructure is single-universe; all uses are in `Type₀`).
- **§3.5 `Splitting` (Lemma 3)**: as planned. The smash-map equality principle
  `⋀→∙Homogeneous≡` (`SmashProduct/Base.agda:177`) lets the second-summand check
  touch only the `inr` points. The `d`-map's push-cube reduces to a 2-line
  `lCancel`/`lUnit` computation.
- **§3.6 endgame**: `hLevΩ+ 1 (2+n)`, `πₙSⁿ≅ℤ (suc n)`, `ST.elim`, `injPos`,
  `znots`; `flipΩPath` + `subst2 _⊴_` aligns `Ω^ (1+k) ∘ Ω` with `Ω^ (2+k)`.
