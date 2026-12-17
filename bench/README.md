# Fixed benchmarks

Compiled executables, measured in instructions under callgrind (wall time
on a shared machine is too noisy):

```
stag-build compile chain -o chain.exe   # also fan, bind
valgrind --tool=callgrind ./chain.exe   # "Collected : N"
```

- `chain`: a chain of 1000 maps, 100 changes of its variable.
- `fan`: a balanced tree of map2s over 512 variables, 4000 changes of
  one variable each (a path of 9 recomputations).
- `bind`: a bind switching between chains of 30 and 21 maps, 2000
  changes.
