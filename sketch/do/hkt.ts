// Adapted from Effect 4.2.1, src/HKT.ts and src/Types.ts.
// Copyright (c) 2023 Effectful Technologies Inc. See THIRD_PARTY_NOTICES.txt.

type Invariant<A> = (_: A) => A;
type Covariant<A> = (_: never) => A;
type Contravariant<A> = (_: A) => void;

/** Type-only key that lets TypeScript infer a dictionary's constructor. */
export declare const URI: unique symbol;

/** Associates an instance with its type lambda without a runtime field. */
export interface TypeClass<F extends TypeLambda> {
  readonly [URI]?: F;
}

/** A constructor supplies a type in terms of the slots it uses. */
export interface TypeLambda {
  readonly In: unknown;
  readonly Out2: unknown;
  readonly Out1: unknown;
  readonly Target: unknown;
}

/** Apply a concrete constructor or retain variance for an abstract one. */
export type Kind<F extends TypeLambda, In, Out2, Out1, Target> = F extends {
  readonly type: unknown;
}
  ? (F & {
      readonly In: In;
      readonly Out2: Out2;
      readonly Out1: Out1;
      readonly Target: Target;
    })["type"]
  : {
      readonly F: F;
      readonly In: Contravariant<In>;
      readonly Out2: Covariant<Out2>;
      readonly Out1: Covariant<Out1>;
      readonly Target: Invariant<Target>;
    };
