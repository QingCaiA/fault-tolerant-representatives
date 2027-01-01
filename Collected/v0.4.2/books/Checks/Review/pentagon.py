from itertools import combinations, product
def check(groups):
    G=range(5)
    U=range(len(groups))
    friends={x:{y for y in U if (groups[y]-groups[x])%5 in (1,4)} for x in U}
    names=[{x} for x in U]+[{x,y} for x,y in combinations(U,2) if y not in friends[x]]
    names.extend(friends[x]-{y} for x in U for y in friends[x])
    for x in U:
        assert {y for y in U if all(not {x,y}<=W for W in names)}==friends[x]
        assert all(friends[x]-name for name in names)
        assert all(any(friends[x]-name=={y} for name in names) for y in friends[x])
        active={x}
        for step in range(4):
            active=set.union(*(friends[z] for z in active))
        assert active==set(U)
    variants=[(g,(g+1+(groups[:i].count(g)%2))%5) for i,g in enumerate(groups)]
    viable=[chosen for chosen in product(*variants)
            if all(chosen[i]!=chosen[j] for i,j in combinations(U,2) if groups[i]!=groups[j])]
    assert viable==[tuple(groups)]
    print('pentagon',len(groups),'available names',len(names),'only fifth-day assignments',viable)
check([0,1,2,3,4]*2)
check([0,1,2,3,4]*2+[1])
check([0,1,2,3,4]*2+[1,2,4])
