export * as Option from './option.ts'
export * as Result from './result.ts'

export interface TypeLambda {
  readonly In: unknown
  readonly Out2: unknown
  readonly Out1: unknown
  readonly Target: unknown
}

export type Kind<F extends TypeLambda, R, O, E, A> = F extends {
  readonly type: unknown
}
  ? (F & {
      readonly In: R
      readonly Out2: O
      readonly Out1: E
      readonly Target: A
    })['type']
  : {
      readonly F: F
      readonly input: (r: R) => void
      readonly outputs: readonly [O, E, A]
    }

declare const instance: unique symbol
export interface Functor<F extends TypeLambda> {
  readonly [instance]?: F
  readonly map: <A, B>(
    f: (a: A) => B,
  ) => <R, O, E>(fa: Kind<F, R, O, E, A>) => Kind<F, R, O, E, B>
}

export const replace =
  <F extends TypeLambda>(F: Functor<F>) =>
  <B>(b: B) =>
    F.map((_a: unknown) => b)
